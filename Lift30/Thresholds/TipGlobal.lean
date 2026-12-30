/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.TipCriterion
/-!
# Classification of all three branches at savings of at least five
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Tips

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}


/-- The cyclic elliptic test, the ellipse with centre, or the two opposite poles. -/
def Classification (P : Finset ℂ) (K : IntermediateField ℚ ℝ) (s : ℕ) : Prop :=
  (∃ F a g r d k A, Description P K s F a g r d k A) ∨
  (∃ p q h, InPattern P p q h ∧ Admissible K (2*(q*h)) ∧ (2*q-1)*h+s=2*P.card) ∨
  (s=6 ∧ ∃ (F : PlaneMap), ∃ p h, P.image F=Twin.config h p ∧ Twin.Valid h p ∧ Admissible K h)

theorem over_frame (he : ∀ x∈P.image F, PointOver K x) : Over K P := by
  have ht := over_image (of_coordinates he) F.symm
  rwa [image_affine_symm] at ht

theorem centre_field (hp : InPattern P x q h) (ha : Admissible K (2*(q*h))) : Over K P := by
  obtain ⟨F,S,D,_,he,hS,_,_⟩ := pattern_frame hp
  obtain ⟨G,hg⟩ := ha.chart
  have hu : P.image F ⊆ insert (0:ℂ) (roots (2*(q*h))) := by
    rw [he,trimmed]
    exact insert_subset_insert _ (sdiff_subset.trans hS.sub)
  apply over_frame (F:=F.trans G)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact hg _ (hu (mem_image_of_mem _ hx))

theorem twin_over (he : P.image F=Twin.config h x) (hv : Twin.Valid h x)
    (ha : Admissible K h) : Over K P := by
  obtain ⟨G,hg⟩ := twin_chart hv ha
  rw [←he] at hg
  apply over_frame (F:=F.trans G)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact hg _ (mem_image_of_mem G (mem_image_of_mem F hx))

theorem Classification.result (c : Classification P K s) (hs : 5≤s) :
    General P ∧ Over K P ∧ (lines P).card+s=2*P.card := by
  rcases c with h|⟨p,q,h,hp,ha,he⟩|⟨rfl,F,x,h,he,hv,ha⟩
  · obtain ⟨hu,hm⟩ := (elliptic_iff hs).mpr h
    exact ⟨hu.general,hm⟩
  · exact ⟨hp.valid.1,centre_field hp ha,by rwa [hp.valid.2.2]⟩
  have hg := hv.general
  have hc := hv.direction_count
  rw [←he] at hg hc
  rw [card_image_of_injective _ F.injective,card_lines_affine] at hc
  exact ⟨by simpa using hg.image_affine F.symm,twin_over he hv ha,hc⟩

theorem classify (hg : General P) (hp : Over K P) (hs : 5≤s)
    (he : (lines P).card+s=2*P.card) (hn : 10^6≤P.card)
    (ha : ∃ F : PlaneMap, Alternatives (P.image F)) : Classification P K s := by
  obtain ⟨F,hF⟩ := ha
  have hc := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  have hg' := hg.image_affine F
  rcases hF.five hg' (by omega) (by omega) with hd|⟨p,t,ho,_⟩
  · have hu : EllipseOrCentre P := ⟨F,fun _ hx => hd _ (mem_image_of_mem F hx)⟩
    rcases hu.cases with hu|⟨x,hx,hu⟩
    · exact .inl ((elliptic_iff hs).mp ⟨hu,hp,he⟩)
    obtain ⟨q,h,hp',hl'⟩ := centred_cyclic_five hg hx hu (by omega) (by omega)
    exact .inr (.inl ⟨x,q,h,hp',hp.pattern_order hp',by rwa [←hl']⟩)
  obtain ⟨hx,hv⟩ := ho.twin hg' (by omega) (by omega)
  have h₁ := hv.direction_count
  have h₂ := hv.card
  rw [←hx,hl,hc] at h₁
  rw [←hx,hc] at h₂
  exact .inr (.inr ⟨by omega,F,p,t,hx,hv,twin_admissible hv (by omega) hp hx⟩)

/-- An absolute threshold independent of the real field, the savings, the
number of layers and the number of points deleted. -/
theorem all_fields (h : Five) :
    ∃ N, ∀ (K : IntermediateField ℚ ℝ) (P : Finset ℂ) s, N≤P.card → 5≤s →
      (General P ∧ Over K P ∧ (lines P).card+s=2*P.card ↔ Classification P K s) := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max N (10^6),fun _ P _ hn hs => ⟨?_,fun c => c.result hs⟩⟩
  rintro ⟨hg,hp,he⟩
  exact classify hg hp hs he (by omega) (hN P hg (by omega) (by omega))

theorem Classification.reduce (c : Classification P K s) (hb : OrderBound K t)
    (hc : t+2<2*P.card ∨ t+8<4*s) (ht : t+3<P.card ∨ 7≤s) :
    ∃ F a g r d k A, Description P K s F a g r d k A := by
  rcases c with h|⟨p,q,h,hp,ha,he⟩|⟨h₆,F,x,h,he,hv,ha⟩
  · exact h
  · obtain ⟨_,hq,_,hu⟩ := hp.parameters
    have := hb _ ha
    have := Nat.mul_le_mul_right h hq
    have hz := dir_add (h:=h) hq
    omega
  have hx := hv.card
  rw [←he,card_image_of_injective _ F.injective] at hx
  have := hb _ ha
  omega

end Directions.BandGap.Lift.Drop.Tips
