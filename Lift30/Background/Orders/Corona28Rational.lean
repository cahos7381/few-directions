module

public import Lift30.Background.Results.JamisonRationalDirections
public import Directions.Occupancy.Five

/-!
# Positive rational-angle incidence beyond the three-halves threshold

The Euclidean statement has no assumption on the convex hull or on the
number of inner points. The same graph constant as in the three-halves
theorem works up to 2n−7. Up to 2n, only a regular rim with exceptional
poles can occur besides a circle with its optional centre.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Sight Grid

variable {P A Q : Finset ℂ} {n m k h v r o : ℕ} {a b p u w : ℂ} {F : PlaneMap}

/-- A Euclidean circle, possibly with the centre, expressed by a similarity. -/
def Round (P : Finset ℂ) : Prop :=
  ∃ u v : ℂ, u≠0 ∧ ∀ x∈P, v+u*x=0 ∨ ‖v+u*x‖=1

theorem Round.ellipse (hc : Round P) : EllipseOrCentre P := by
  obtain ⟨u,v,hu,hv⟩ := hc
  obtain ⟨L,hL⟩ := Sight.plane (v:=v) hu
  exact ⟨L,fun x hx => by rw [hL];exact hv x hx⟩

/-- A block of v points on a regular polygon is expensive if an order-n
set of poles remains. Here o counts poles and r the unused directions. -/
theorem pole_cost (ho : 0<o) (hv : 18≤v) (hs : v≤n) (hu : r+v≤m) (hm : m≤2*n)
    (hb : m≤32*o) (hc : o*(v-18)^2 ≤ r*(54*o + 2*v)) : v^2 ≤ 154*n := by
  have hl : r*(2*v) ≤ 32*o*(2*v) := Nat.mul_le_mul_right _ (by omega)
  have hh := Nat.mul_le_mul_left (54*o) hu
  have hz : (v-18)^2 + 54*v ≤ 54*m + 32*2*v := by
    apply Nat.le_of_mul_le_mul_left _ ho
    linarith only [hc,hl,hh]
  have := Ray.drop_sq hv
  omega

/-- A polygon containing more than √(154n) vertices forces almost all
points onto its Euclidean circle. -/
theorem rim_mass (hg : General P) (hn : 60000 ≤ P.card) (hm : (lines P).card ≤ 2*P.card)
    (ha : A ⊆ P) (hh : 0<h) (hu : A ⊆ roots h) (hs : 154*P.card < A.card^2) :
    55000 ≤ (onCircle P).card ∧ 1000*(codes P).card ≤ 2174*(onCircle P).card := by
  have hv : 18≤A.card := by
    by_contra! e
    have := Nat.pow_le_pow_left e.le 2
    omega
  have ho : 16*(Ray.poles P).card < P.card := by
    by_contra! e
    exact hs.not_ge (pole_cost (by omega) hv (card_le_card ha)
      (Ray.unused hg ha hu hh (by omega)) hm (by omega) (Ray.mass ha hh hu))
  have he : P.card ≤ (onCircle P).card + (Ray.poles P).card + 1 := Ray.near_rim P
  rw [←card_lines]
  omega

theorem resolved (hg : General P) (hn : 60000 ≤ P.card) (hm : (lines P).card ≤ 2*P.card)
    (ha : A ⊆ P) (hh : 0<h) (hu : A ⊆ roots h) (hs : 154*P.card < A.card^2)
    (h1 : 1∈A) :
    DiscType P ∨ ∃ p h, Outlying P p h := by
  by_cases he : DiscType P
  · exact .inl he
  unfold DiscType at he
  push Not at he
  obtain ⟨p,hp,hp0,hp'⟩ := he
  obtain ⟨hn',hm'⟩ := rim_mass hg hn hm ha hh hu hs
  have ht : 1 ∈ onCircle P := mem_filter.mpr ⟨ha h1,norm_one⟩
  obtain ⟨k,hk,hr,hz,ho⟩ := Strips.only_two hg ht hn' hm' hp hp0 hp'
  exact .inr ⟨p,k,hk,hr,hz,hp,hp0,hp',ho⟩

theorem offset_error (hn : 60000 ≤ n) (hk : k^2 ≤ 154*n) :
    (n*(3*(k+2)))^3 ≤ n^5*900 := by
  have hl : 12*k ≤ n := by nlinarith
  have hu : (3*(k+2))^2 ≤ 1800*n := by nlinarith
  have ht : 2*(3*(k+2)) ≤ n := by omega
  have hx := Nat.mul_le_mul hu ht
  rw [mul_pow]
  linarith only [Nat.mul_le_mul_left (n^3) hx]

theorem large_block (hg : General P) (hn : 60000 ≤ P.card)
    (he : P.card^5*Sight.constant < (countPairs P)^3) :
    ∃ (A : Finset ℂ) (h : ℕ) (u v : ℂ), A⊆P ∧ 0<h ∧ u≠0 ∧
      (∀ x∈A, v+u*x∈roots h) ∧ 154*P.card < A.card^2 := by
  obtain ⟨h,hh,hc⟩ := pair_order P
  have ht : ¬Sight.thin P h (Nat.sqrt (154*P.card)) := by
    intro ht
    rw [hc] at he
    exact he.not_ge (Sight.combine (Sight.graph hg hh ht)
      (offset_error hn (Nat.sqrt_le' _)))
  unfold Sight.thin at ht
  push Not at ht
  obtain ⟨A,ha,u,v,hu,hv,hs⟩ := ht
  refine ⟨A,h,u,v,ha,hh,hu,hv,?_⟩
  rw [sq]
  exact lt_of_not_ge (fun hA => hs.not_ge (Nat.le_sqrt.mpr hA))

theorem block_frame (ha : A ⊆ P) (hh : 0<h) (hu : u≠0)
    (hw : ∀ x∈A, w+u*x∈roots h) (hA : A.Nonempty) :
    ∃ (F : PlaneMap) (b a : ℂ), b≠0 ∧ (∀ x, F x=a+b*x) ∧
      A.image F ⊆ P.image F ∧ A.image F ⊆ roots h ∧ 1∈A.image F := by
  obtain ⟨y,hy⟩ := hA
  let d := w+u*y
  have hd : d∈roots h := hw y hy
  have hn := unit_ne (roots_unit hh hd)
  have hb := mul_ne_zero (inv_ne_zero hn) hu
  obtain ⟨F,hF⟩ := Sight.plane (v:=d⁻¹*w) hb
  refine ⟨F,d⁻¹*u,d⁻¹*w,hb,hF,image_mono _ ha,image_subset_iff.mpr ?_,?_⟩
  · intro x hx
    rw [hF,mul_assoc,←mul_add]
    exact mul_mem_roots hh (inv_mem_roots hh hd) (hw x hx)
  exact mem_image.mpr ⟨y,hy,by rw [hF,mul_assoc,←mul_add];exact inv_mul_cancel₀ hn⟩

/-- The signed pair count is taken in the given Euclidean coordinates.
Only a direct similarity is used to reach either normal form. -/
theorem rational_alternatives (hg : General P) (hn : 60000 ≤ P.card)
    (hm : (lines P).card ≤ 2*P.card) (he : P.card^5*Sight.constant < (countPairs P)^3) :
    ∃ (F : PlaneMap) (b a : ℂ), b≠0 ∧ (∀ x, F x=a+b*x) ∧
      (DiscType (P.image F) ∨ ∃ p h, Outlying (P.image F) p h) := by
  obtain ⟨A,h,u,v,ha,hh,hu,hv,hs⟩ := large_block hg hn he
  have hA : A.Nonempty := card_pos.mp (by
    by_contra! h'
    rw [show A.card=0 by omega] at hs
    simp at hs)
  obtain ⟨F,b,a,hb,hf,ht,hg',h1⟩ := block_frame ha hh hu hv hA
  have hc := card_image_of_injective P F.injective
  have hd := card_lines_affine F P
  refine ⟨F,b,a,hb,hf,resolved (hg.image_affine F) (by omega) (by omega) ht hh hg' ?_ h1⟩
  rwa [hc,card_image_of_injective _ F.injective]

/-- The rational-angle jump extends to a saving of just seven directions. -/
theorem rational_round (hg : General P) (hn : 60000 ≤ P.card)
    (hm : (lines P).card + 7 ≤ 2*P.card) (he : P.card^5*Sight.constant < (countPairs P)^3) :
    Round P := by
  obtain ⟨F,b,a,hb,hf,ha⟩ := rational_alternatives hg hn (by omega) he
  have hd : DiscType (P.image F) := by
    rcases ha with hd|⟨p,h,ho⟩
    · exact hd
    have := ho.lower (hg.image_affine F)
    rw [card_image_of_injective _ F.injective,card_lines_affine] at this
    omega
  exact ⟨b,a,hb,fun x hx => by rw [←hf];exact hd _ (mem_image_of_mem _ hx)⟩

theorem rational_affine (hg : General P) (hn : 60000 ≤ P.card)
    (hm : (lines P).card + 7 ≤ 2*P.card)
    (he : P.card^5*Sight.constant < (countPairs (P.image F))^3) :
    EllipseOrCentre P := by
  have hc := card_image_of_injective P F.injective
  have hd := card_lines_affine F P
  obtain ⟨G,hG⟩ := (rational_round (hg.image_affine F) (by omega) (by omega)
    (by rwa [hc])).ellipse
  exact ⟨F.trans G,fun _ hx => hG _ (mem_image_of_mem _ hx)⟩

end Directions.Corona

