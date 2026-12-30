module

public import Lift30.Background.Rigidity.Escape28Local

/-!
# Observers in a microscopic affine chart

The observer used for separation is the actual partner of one endpoint.
Consequently even if limiting velocities coincide, a collision of both
coordinates is excluded.
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {P : Finset ℂ} {e f : ℂ × ℂ} {x y z : ℂ} {μ d s : ℝ} {B L R T : ℕ}

def τ (B : ℕ) : ℝ := 1/(4*(B:ℝ))
def width (B T : ℕ) : ℝ := τ B/(16*((T:ℝ)+1))
def radius (B T : ℕ) := 16*B^2*T
def readout (μ d : ℝ) (x : ℂ) := μ*level d x
def angle (e : ℂ × ℂ) := slope e.1 e.2

def Bounded (P : Finset ℂ) (B : ℕ) :=
  ∀ x ∈ P, |x.re| ≤ B ∧ |x.im| ≤ B

structure Long (P : Finset ℂ) (B : ℕ) (e : ℂ × ℂ) : Prop where
  mem : e ∈ Sectors.pairs P
  span : 4*τ B ≤ e.2.re-e.1.re

theorem Long.fst (h : Long P B e) : e.1 ∈ P :=
  (mem_product.mp (mem_filter.mp h.mem).1).1

theorem Long.snd (h : Long P B e) : e.2 ∈ P :=
  (mem_product.mp (mem_filter.mp h.mem).1).2

theorem Long.lt (h : Long P B e) : e.1.re < e.2.re := (mem_filter.mp h.mem).2

theorem Long.direction (h : Long P B e) : angle e ∈ slopeSet P := slope_mem h.fst h.snd h.lt

theorem tau_pos (hb : 0 < B) : 0 < τ B := by unfold τ; positivity

theorem width_pos (hb : 0 < B) (T : ℕ) : 0 < width B T := by
  unfold width
  have := tau_pos hb
  positivity

theorem width_small (hb : 0 < B) (T : ℕ) : 4*width B T ≤ τ B ∧ (T:ℝ)*(4*width B T) ≤ τ B := by
  have he : width B T*(16*((T:ℝ)+1)) = τ B := div_mul_cancel₀ _ (by positivity)
  have hw := width_pos hb T
  have hu := mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) hw.le
  constructor <;> linarith only [he,hw,hu]

theorem readout_sub (h : x.re ≠ y.re) (μ d : ℝ) :
    readout μ d x-readout μ d y = μ*(slope x y-d)*(x.re-y.re) := by
  have he : x.im-y.im = slope x y*(x.re-y.re) := by
    rcases lt_or_gt_of_ne h with p|p
    · rw [slope_eq p]
      field_simp
      ring
    rw [slope_symm,slope_eq p,div_mul_cancel₀ _ (sub_ne_zero.mpr p.ne')]
  unfold readout level
  linarith only [congrArg (μ * ·) he]

theorem Long.same (h : Long P B e) (μ : ℝ) :
    readout μ (angle e) e.1 = readout μ (angle e) e.2 := by
  rw [← sub_eq_zero,readout_sub h.lt.ne,angle,sub_self,mul_zero,zero_mul]

theorem rotate_sub (x y : ℂ) (μ d s : ℝ) :
    readout μ d x-readout μ d y = (readout μ s x-readout μ s y)+μ*(s-d)*(x.re-y.re) := by
  unfold readout level
  ring

theorem Long.isolated (h : Long P B e) (hp : Wiring.Regular P) (hb : 0 < B)
    (hi : ∀ d ∈ slopeSet P, |μ*(d-angle e)| < 1/2 → d = angle e)
    (hx : x ∈ P) (hx' : |x.re-e.1.re| ≤ τ B)
    (hu : |readout μ (angle e) x-readout μ (angle e) e.1| ≤ τ B) : x = e.1 := by
  have ht := tau_pos hb
  have hg : 3*τ B ≤ e.2.re-x.re := by linarith only [h.span,(abs_le.mp hx').2]
  have hv : x.re < e.2.re := by linarith only [ht,hg]
  rw [h.same μ,readout_sub hv.ne,abs_mul,abs_of_neg (sub_neg.mpr hv)] at hu
  have hh : |μ*(slope x e.2-angle e)| < 1/2 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ -(x.re-e.2.re) by linarith only [hv])
    linarith only [hu,ht,hg]
  have he := hi _ (slope_mem hx h.snd hv) hh
  apply hp.unique (i := tick P e.1 e.2)
  · exact Wiring.Edge.flip ⟨hx,h.snd,ne_of_apply_ne _ hv.ne,congrArg (rank _) he⟩
  exact Wiring.Edge.flip ⟨h.fst,h.snd,ne_of_apply_ne _ h.lt.ne,rfl⟩

theorem Long.separated (h : Long P B e) (hp : Wiring.Regular P) (hb : 0 < B)
    (hi : ∀ d ∈ slopeSet P, |μ*(d-angle e)| < 1/2 → d = angle e)
    (hx : x ∈ P) (hne : x ≠ e.1) :
    τ B ≤ |x.re-e.1.re|+|readout μ (angle e) x-readout μ (angle e) e.1| := by
  by_contra! hu
  exact hne (h.isolated hp hb hi hx
    (by linarith only [hu,abs_nonneg (readout μ (angle e) x-readout μ (angle e) e.1)])
    (by linarith only [hu,abs_nonneg (x.re-e.1.re)]))

theorem fan_count {A : Finset ℂ} (hp : Wiring.Regular P)
    (hw : Window (slopeSet P) L T R μ d) (hz : z ∈ P) (ha : A ⊆ P)
    (hs : ∀ x ∈ A, x.re ≠ z.re ∧
      |readout μ d x-readout μ d z| ≤ (R:ℝ)*|x.re-z.re|) :
    A.card ≤ 4*R+1 := by
  let r := rank (slopeSet P) d
  let f (x : ℂ) := tick P z x
  have hu (x) (hx : x ∈ A) : f x + 2*R ∈ Icc r (r+4*R) := by
    obtain ⟨hne,he⟩ := hs x hx
    rw [readout_sub hne,slope_symm,abs_mul] at he
    have hm : |μ*(slope z x-d)| ≤ R :=
      le_of_mul_le_mul_right he (abs_pos.mpr (sub_ne_zero.mpr hne))
    have ht := hw.count _ (Wiring.Edge.mem (i := f x)
      ⟨hz,ha hx,ne_of_apply_ne _ hne.symm,rfl⟩) hm
    change f x ≤ r+2*R ∧ r ≤ f x+2*R at ht
    exact mem_Icc.mpr ⟨ht.2,by omega⟩
  have hv : Set.InjOn (fun x => f x+2*R) ↑A := by
    intro x hx y hy he
    exact hp.unique (i := f y)
      ⟨hz,ha hx,ne_of_apply_ne _ (hs x hx).1.symm,Nat.add_right_cancel he⟩
      ⟨hz,ha hy,ne_of_apply_ne _ (hs y hy).1.symm,rfl⟩
  apply (card_le_card_of_injOn (fun x => f x+2*R) hu hv).trans
  rw [Nat.card_Icc]
  omega

end Directions.BandGap.Escape28.Clock
