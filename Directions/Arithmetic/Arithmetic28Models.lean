module

public import Directions.Arithmetic.Arithmetic28Conic
public import Directions.Occupancy.GapFive

/-!
# Eliminating the central and exterior models over a number field

A subset of more than three quarters of a regular direction orbit
contains four consecutive directions. The centred model is that dense
unless the number of radial layers is two. In that case its period alone
bounds the number of points. The exterior model already contains one
whole orbit of directions.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.Arithmetic

open Corona Grid Phase
variable {K : IntermediateField ℚ ℝ} {P D : Finset ℂ} {p w : ℂ} {q h : ℕ}

theorem Over.image (hp : Over K P) (F : PlaneMap) : Over K (P.image F) := by
  obtain ⟨G,hG⟩ := hp
  refine ⟨F.symm.trans G,?_⟩
  have e : (P.image F).image (F.symm.trans G) = P.image G := by
    rw [image_image]
    exact image_congr fun x _ => by simp
  rwa [e]

theorem four_in_support {U : Finset ℂ} (hh : 0<h) (hw : IsPrimitiveRoot w h)
    (hu : Periodic U h) (hs : D ⊆ U) (hd : 3*U.card < 4*D.card) :
    ∃ z∈D, w*z∈D ∧ w^2*z∈D ∧ w^3*z∈D := by
  let E := fun i : ℕ => U.filter (fun z => w^i*z ∉ D)
  have he (i : ℕ) : (E i).card ≤ U.card-D.card := by
    have hx : (E i).image (w^i*·) ⊆ U \ D := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hr,hx⟩ := mem_filter.mp hx
      have ht : w^i∈roots h :=
        (mem_roots hh).mpr (by rw [←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow])
      exact mem_sdiff.mpr ⟨hu _ ht _ hr,hx⟩
    have hb := card_le_card hx
    rwa [card_image_of_injective _ (mul_right_injective₀ (pow_ne_zero i (hw.ne_zero hh.ne'))),
      card_sdiff_of_subset hs] at hb
  by_contra! hn
  have hx : U ⊆ (range 4).biUnion E := by
    intro z hz
    apply mem_biUnion.mpr
    by_cases h0 : z∈D
    · by_cases h1 : w*z∈D
      · by_cases h2 : w^2*z∈D
        · exact ⟨3,by decide,mem_filter.mpr ⟨hz,hn z h0 h1 h2⟩⟩
        exact ⟨2,by decide,mem_filter.mpr ⟨hz,h2⟩⟩
      exact ⟨1,by decide,mem_filter.mpr ⟨hz,by simpa using h1⟩⟩
    exact ⟨0,by decide,mem_filter.mpr ⟨hz,by simpa using h0⟩⟩
  have hle := (card_le_card hx).trans (card_biUnion_le.trans
    (sum_le_sum (fun i _ => he i)))
  rw [sum_const,card_range,smul_eq_mul] at hle
  have := card_le_card hs
  omega

theorem four_in_dense (hh : 0<h) (hw : IsPrimitiveRoot w h)
    (hs : D ⊆ roots h) (hd : 3*h < 4*D.card) :
    ∃ z∈D, w*z∈D ∧ w^2*z∈D ∧ w^3*z∈D :=
  four_in_support hh hw (fun _ hx _ hy => mul_mem_roots hh hx hy) hs (by rwa [card_roots hh])

variable [FiniteDimensional ℚ K]

theorem Over.dense_period (hp : Over K P) (F : PlaneMap) (hh : 1<h)
    (hu : Periodic D h) (hs : codes (P.image F) ⊆ D) (hd : 3*D.card < 4*(lines P).card) :
    h.totient ∣ 2*Module.finrank ℚ K := by
  have hw := isPrimitiveRoot_exp h (by omega)
  obtain ⟨_,ha,hb,hc,hd'⟩ := four_in_support (by omega) hw hu hs
    (by rw [card_codes_affine,←card_lines];exact hd)
  exact hp.four F hh hw ha hb hc hd'

theorem Over.dense (hp : Over K P) (F : PlaneMap) (hh : 1<h)
    (hs : codes (P.image F) ⊆ roots h) (hd : 3*h < 4*(lines P).card) :
    h.totient ∣ 2*Module.finrank ℚ K := by
  have hw := isPrimitiveRoot_exp h (by omega)
  obtain ⟨_,ha,hb,hc,hd'⟩ := four_in_dense (by omega) hw hs
    (by rw [card_codes_affine,←card_lines];exact hd)
  exact hp.four F hh hw ha hb hc hd'

theorem Over.pattern (hp : Over K P) (hs : InPattern P p q h) :
    P.card ≤ 2*capacity (Module.finrank ℚ K)+1 := by
  obtain ⟨_,hq,_,hn⟩ := hs.parameters
  obtain ⟨hh,hx,F,_,he,_⟩ := pattern_codes hs
  have hl := hs.valid.2.2
  have hm : 0 < (lines P).card := by rw [hl];exact Nat.mul_pos (by omega) (by omega)
  have hu := le_capacity Module.finrank_pos (hp.period F hm (by omega : 1<h)
    (by rw [he];exact hx.periodic))
  by_cases hf : q=2
  · subst q
    omega
  have hc : 3*h ≤ q*h := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.sub_mul,one_mul,mul_assoc] at hl
  have hh' := le_capacity Module.finrank_pos (hp.dense F (by omega : 1<2*(q*h))
    (by rw [he]; exact wheel_roots hq (by omega)) (by omega))
  omega

theorem Over.outlying (hp : Over K P) (F : PlaneMap) (ho : Outlying (P.image F) p h) :
    P.card ≤ capacity (Module.finrank ℚ K)+3 := by
  have ht := ho.size_zero
  rw [card_image_of_injective _ F.injective] at ht
  have hle := ho.regular.size ho.pos
  have hh : 1<h := by have := ho.regular.dense; omega
  have hz : ∀ c∈roots h, c*(-1)∈codes (P.image F) := by
    intro c hc
    apply codes_mono (show onCircle (P.image F) ⊆ P.image F from filter_subset ..)
    rw [ho.regular.dirs]
    exact mem_image.mpr ⟨c,hc,mul_comm ..⟩
  have := le_capacity Module.finrank_pos (hp.orbit F hh hz)
  omega

/-- Once the structural alternatives are available, only an ellipse can reach 2n−5. -/
theorem Over.only_ellipse (hp : Over K P) (hg : General P)
    (hn : 147≤P.card) (hk : 2*capacity (Module.finrank ℚ K)+1 < P.card)
    (hm : (lines P).card+5 ≤ 2*P.card) (ha : ∃ F : PlaneMap, Alternatives (P.image F)) :
    OnEllipse P := by
  obtain ⟨F,hF⟩ := ha
  have hc := card_image_of_injective P F.injective
  have hl := card_lines_affine F P
  rcases hF.five (hg.image_affine F) (by omega) (by omega) with hd|⟨p,h,ho,_⟩
  · have he : EllipseOrCentre P := ⟨F,fun _ hx => hd _ (mem_image_of_mem F hx)⟩
    rcases he.cases with he|⟨p,hp',hc⟩
    · exact he
    obtain ⟨q,h,hs,_⟩ := centred_cyclic_five hg hp' hc hn hm
    exact (hk.not_ge (hp.pattern hs)).elim
  have := hp.outlying F ho
  omega

/-- In degree one, deficiency at least five forces equality and complete hexagonal layers. -/
theorem Over.hexagons (hp : Over K P) (hk : Module.finrank ℚ K = 1)
    (he : OnEllipse P) (hm : (lines P).card+5≤2*P.card) :
    6 ∣ P.card ∧ (lines P).card+6 = 2*P.card ∧
      ∃ F : PlaneMap, UnitSet (P.image F) ∧ Periodic (P.image F) 6 ∧
        Exact (codes (P.image F)) 6 := by
  obtain ⟨F,h,k,hh,hd,hu,hx,hl,hc,hf⟩ := hp.ellipse_data he hm
  rw [hk] at hd
  have hi := le_capacity (by decide : 0<1) hd
  rw [capacity_one] at hi
  have hh' : h=6 := by
    by_contra hn
    rw [show h=5 by omega] at hd
    exact absurd hd (by decide)
  subst h
  have hn : P.card=k*6 := by omega
  exact ⟨⟨k,by omega⟩,by omega,F,hu,hf hn,hx⟩

end Directions.Arithmetic
