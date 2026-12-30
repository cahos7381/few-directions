/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapEnergy
public import Lift30.Background.Rigidity.Escape28Horizon

/-!
# Sparse five-direction frames with two nondegenerate triangles
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Dilations Sift Escape28.Clock

namespace LineBound

variable {P : Finset ℂ} {x y z u x' y' z' : ℂ} {k : ℝ}
    {s : ℂ → ℂ} {B q K D D₀ T : ℕ} {Q : Finset Five}

def viewLimit (B K D : ℕ) := LineBound.limit B (65536*(B+1)^3*K^10*D^5) + 1

theorem sparse_view {K D : ℕ} {E : Finset (ℂ × ℂ)} (hg : LineBound P B)
    (hn : viewLimit B K D ≤ P.card) (he : E ⊆ P ×ˢ P) (s : ℂ → ℂ)
    (hc : (E.image (view (signed s))).card ≤ D * P.card) : K * E.card < P.card^2 := by
  by_contra! hm
  exact hc.not_gt (LineBound.distinct_vectors hg (valid P s) he hm
    (show LineBound.limit B (65536*(B+1)^3*K^10*D^5) < P.card from hn))

theorem pin_at (hn : ¬Collinear ℝ ({x,y,z} : Set ℂ)) (hxy : x ≠ y) (hxz : x ≠ z)
    (hxy' : x' ≠ y') (hxz' : x' ≠ z')
    (h₁ : code (z'-x') = code (z-x)) (h₂ : code (y'-x') = code (y-x))
    (h₃ : z'-y' = k • (z-y)) :
    y'-x' = k • (y-x) := by
  have hd : turn x z y ≠ 0 := by
    intro he
    apply hn
    rw [collinear_iff_code hxy hxz]
    exact ((collinear_iff_code hxz hxy).mp ((collinear_iff_turn hxz hxy).mpr he)).symm
  exact (triangle_pin hd h₁ h₂ (sub_ne_zero.mpr hxz'.symm) (sub_ne_zero.mpr hxy'.symm)
    (by rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,h₃])).2

theorem frame_view (hn : ¬Collinear ℝ ({x,y,z} : Set ℂ))
    (hm : ¬Collinear ℝ ({s x,y,z} : Set ℂ)) (h : Frame P x (s x) y z)
    (h' : Frame P x' (s x') y' z') (he : word x' (s x') y' z' = word x (s x) y z) :
    view (signed s) (x',y') = view (signed s) (x,y) := by
  simp only [word,Prod.mk.injEq] at he
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := he
  obtain ⟨k,hk,hscale⟩ := parallel_factor h₃
    (sub_ne_zero.mpr h'.yz.symm) (sub_ne_zero.mpr h.yz.symm)
  have hy := LineBound.pin_at hn h.xy h.xz h'.xy h'.xz h₁ h₂ hscale
  have hu := LineBound.pin_at hm h.uy h.uz h'.uy h'.uz h₄ h₅ hscale
  apply view_equal hk h.xu.symm hy
  rw [show s x'-x'=(y'-x')-(y'-s x') by ring,hy,hu,← smul_sub]
  congr 1
  ring

def Pinned (P : Finset ℂ) (x u y z : ℂ) :=
  Frame P x u y z ∧ ¬Collinear ℝ ({x,y,z} : Set ℂ) ∧ ¬Collinear ℝ ({u,y,z} : Set ℂ)

def goodFrames (P : Finset ℂ) (Q : Finset Five) (s : ℂ → ℂ) :=
  (P ×ˢ P).filter fun e => ∃ z, Pinned P e.1 (s e.1) e.2 z ∧ word e.1 (s e.1) e.2 z ∈ Q

theorem frames_few (hg : LineBound P B) (hn : viewLimit B K D₀ ≤ P.card)
    (hq : Q.card ≤ D₀ * P.card) (s : ℂ → ℂ) :
    K * (goodFrames P Q s).card < P.card^2 := by
  let Rel := fun (e : ℂ × ℂ) (w : Five) =>
    ∃ z, Pinned P e.1 (s e.1) e.2 z ∧ word e.1 (s e.1) e.2 z = w
  refine LineBound.sparse_view hg hn (filter_subset _ _) s ((codebook Rel ?_ ?_).trans hq)
  · intro e he
    obtain ⟨z,hf,hw⟩ := (mem_filter.mp he).2
    exact ⟨_,hw,z,hf,rfl⟩
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ w _ ⟨z,hz,he⟩ ⟨z',hz',he'⟩
    exact LineBound.frame_view hz'.2.1 hz'.2.2 hz'.1 hz.1 (he.trans he'.symm)

def horizon (B q K D : ℕ) : ℕ := 1+q*(LineBound.viewLimit B (q*D^2) (q*K^5))

theorem horizon_count (hq : 0 < q) (ht : horizon B q K D ≤ T)
    (hp : LineBound P B) (hn : P.card ≤ D*T) {G : ℕ → Finset ℂ}
    (hg : ∀ i < T, (G i).card ≤ K) (f : ℂ → ℂ) :
    q*(goodFrames P (tickets T G) f).card < T^2 := by
  let E := goodFrames P (tickets T G) f
  have hs : E ⊆ P ×ˢ P := filter_subset ..
  have h₀ : E.card ≤ P.card^2 := (card_le_card hs).trans_eq (by rw [card_product,sq])
  have ht' : 0 < T := by unfold horizon at ht; omega
  by_contra! he
  change T^2 ≤ q*E.card at he
  have hj : T ≤ q*P.card := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [mul_pow]
    exact he.trans (Nat.mul_le_mul (Nat.le_self_pow (by decide : 2 ≠ 0) _) h₀)
  have hn' : LineBound.viewLimit B (q*D^2) (q*K^5) ≤ P.card := by
    apply Nat.le_of_mul_le_mul_left _ hq
    unfold horizon at ht
    omega
  have h' := LineBound.frames_few hp hn' ((tickets_card hg).trans
    ((Nat.mul_le_mul_right _ hj).trans_eq (show q*P.card*K^5=q*K^5*P.card by ring))) f
  change q*D^2*E.card < P.card^2 at h'
  have hk : P.card^2 ≤ D^2*T^2 :=
    (Nat.pow_le_pow_left hn 2).trans_eq (by rw [mul_pow])
  exact h'.not_ge (hk.trans ((Nat.mul_le_mul_left (D^2) he).trans_eq (by ring)))

def GoodColumn (P : Finset ℂ) (f : ℂ → ℂ) (G : Finset ℂ) (x y : ℂ) :=
  ∃ z, Pinned P x (f x) y z ∧ word x (f x) y z ∈ words G

theorem grid_sparse (hq : 0 < q) (ht : horizon B q K D ≤ T)
    (hp : LineBound P B) (hn : P.card ≤ D*T) {G : ℕ → Finset ℂ}
    (hg : ∀ i < T, (G i).card ≤ K) (f : ℂ → ℂ)
    {A : Finset (ℕ × ℕ)} (hi : ∀ a ∈ A, a.1 < T)
    {p : ℕ × ℕ → ℂ × ℂ} (hj : Set.InjOn p ↑A)
    (he : ∀ a ∈ A, GoodColumn P f (G a.1) (p a).1 (p a).2) :
    q*A.card < T^2 := by
  apply lt_of_le_of_lt _ (LineBound.horizon_count hq ht hp hn hg f)
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn p _ hj
  intro a ha
  obtain ⟨z,hf,hw⟩ := he a ha
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hf.1.left,hf.1.right⟩,z,hf,
    mem_biUnion.mpr ⟨a.1,mem_range.mpr (hi a ha),hw⟩⟩

end LineBound

end Directions.BandGap.Lift


