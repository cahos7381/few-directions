module

public import Lift30.Background.Rigidity.Escape28Horizon

/-!
# A marked row of trajectories and the five-direction test

The type α carries labels, including coincident limit points. The
finite realization is required to separate labels, not the limit.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

structure Row (α : Type) where
  live : Set α
  v : α → ℝ
  u : α → ℝ
  lab : ℤ → ℕ → ℕ

namespace Row

variable {α : Type} {R : Row α} {x y z : α} {f : α → α} {i j L K T D q : ℕ}
    {V : Finset α}

def meet (R : Row α) (x y : α) := (R.u x-R.u y)/(R.v x-R.v y)
def place (R : Row α) (x y : α) := R.u x-R.meet x y*R.v x

def ClockEdge (R : Row α) (L : ℕ) (i : ℤ) (x y : α) :=
  R.v x ≠ R.v y ∧ |R.meet x y-i| ≤ (L:ℝ)

def CanRead (R : Row α) : Prop :=
  ∀ V : Finset α, ↑V ⊆ R.live → ∀ T L : ℕ, ∃ (p : α → ℂ) (G : ℕ → Finset ℂ),
    Set.InjOn p ↑V ∧ General (V.image p) ∧ ∀ i < T,
      (G i).card ≤ R.lab i L ∧
      ∀ x ∈ V, ∀ y ∈ V, ClockEdge R L i x y → code (p y-p x) ∈ G i

def Seen (R : Row α) (L : ℕ) (i j : ℤ) (x : α) :=
  x ∈ R.live ∧ |R.v x| ≤ L ∧ |R.u x-i*R.v x-j| ≤ L

structure Scene (R : Row α) (f : α → α) (L : ℕ) (i j : ℤ) (x y z : α) : Prop where
  panel : R.meet x y ∈ Set.Ico (i:ℝ) ((i:ℝ)+1)
  lane : R.place x y ∈ Set.Ico (j:ℝ) ((j:ℝ)+1)
  left : R.Seen L i j x
  move : R.Seen L i j (f x)
  right : R.Seen L i j y
  extra : R.Seen L i j z
  changed : x ≠ f x
  same : R.v x = R.v (f x)
  xy : R.ClockEdge L i x y
  xz : R.ClockEdge L i x z
  yz : R.ClockEdge L i y z
  uy : R.ClockEdge L i (f x) y
  uz : R.ClockEdge L i (f x) z

def Cell (R : Row α) (f : α → α) (K L : ℕ) (i j : ℤ) : Prop :=
  R.lab i L ≤ K ∧ ∃ x y z, R.Scene f L i j x y z

def Covers (R : Row α) (L T : ℕ) (V : Finset α) : Prop :=
  ↑V ⊆ R.live ∧ ∀ x ∈ R.live, |R.u x| ≤ (L+1:ℝ)*T → x ∈ V

def Economical (R : Row α) (D L T : ℕ) : Prop :=
  ∃ V : Finset α, R.Covers L T V ∧ V.card ≤ D*T

theorem Seen.mem (h : R.Seen L i j x) (hv : R.Covers L T V) (hi : i < T) (hj : j < T) :
    x ∈ V := by
  apply hv.2 x h.1
  have hi' : (i:ℝ)+1 ≤ T := by exact_mod_cast hi
  have hj' : (j:ℝ) ≤ T := by exact_mod_cast hj.le
  have hu : |R.u x| ≤ (j:ℝ)+L*((i:ℝ)+1) := by
    have hv := abs_le.mp h.2.1
    have hu := abs_le.mp h.2.2
    push_cast at hu
    exact abs_le.mpr ⟨by linarith only [hu.1,mul_le_mul_of_nonneg_left hv.1 (Nat.cast_nonneg (α:=ℝ) i),Nat.cast_nonneg (α:=ℝ) j],
      by linarith only [hu.2,mul_le_mul_of_nonneg_left hv.2 (Nat.cast_nonneg (α:=ℝ) i)]⟩
  exact hu.trans ((add_le_add hj' (mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg L))).trans_eq
    (by ring))

theorem Scene.index {a b : ℕ} {w : α}
    (h : R.Scene f L i j x y z) (h' : R.Scene f L a b x y w) :
    i = a ∧ j = b := by
  have aux {r s : ℕ} {t : ℝ} (hr : t ∈ Set.Ico (r:ℝ) (r+1))
      (hs : t ∈ Set.Ico (s:ℝ) (s+1)) : r=s := by
    have h₁ : r < s+1 := by exact_mod_cast hr.1.trans_lt hs.2
    have h₂ : s < r+1 := by exact_mod_cast hs.1.trans_lt hr.2
    omega
  have hp := h.panel
  have hp' := h'.panel
  have hl := h.lane
  have hl' := h'.lane
  push_cast at hp hp' hl hl'
  exact ⟨aux hp hp',aux hl hl'⟩

def moved [Nonempty α] (p : α → ℂ) (V : Finset α) (f : α → α) (a : ℂ) :=
  p (f (Function.invFunOn p ↑V a))

theorem Scene.record [Nonempty α] (h : R.Scene f L i j x y z)
    (hv : R.Covers L T V) (hi : i < T) (hj : j < T) {p : α → ℂ}
    (hp : Set.InjOn p ↑V) {G : Finset ℂ}
    (hg : ∀ x ∈ V, ∀ y ∈ V, ClockEdge R L i x y → code (p y-p x) ∈ G) :
    InColumn (V.image p) (moved p V f) G (p x) (p y) := by
  have hx := h.left.mem hv hi hj
  have hy := h.right.mem hv hi hj
  have hz := h.extra.mem hv hi hj
  have hu := h.move.mem hv hi hj
  unfold InColumn moved
  rw [hp.leftInvOn_invFunOn hx]
  refine ⟨p z,⟨mem_image_of_mem _ hx,mem_image_of_mem _ hu,mem_image_of_mem _ hy,
    mem_image_of_mem _ hz,(hp.ne_iff hx hu).mpr h.changed,
    (hp.ne_iff hx hy).mpr (ne_of_apply_ne _ h.xy.1),(hp.ne_iff hx hz).mpr (ne_of_apply_ne _ h.xz.1),
    (hp.ne_iff hu hy).mpr (ne_of_apply_ne _ h.uy.1),(hp.ne_iff hu hz).mpr (ne_of_apply_ne _ h.uz.1),
    (hp.ne_iff hy hz).mpr (ne_of_apply_ne _ h.yz.1)⟩,?_⟩
  exact mem_product.mpr ⟨hg x hx z hz h.xz,mem_product.mpr
    ⟨hg x hx y hy h.xy,mem_product.mpr ⟨hg y hy z hz h.yz,mem_product.mpr
      ⟨hg _ hu z hz h.uz,hg _ hu y hy h.uy⟩⟩⟩⟩

end Row
end Directions.BandGap.Escape28.Clock
