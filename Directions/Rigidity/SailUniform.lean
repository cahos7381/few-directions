module

public import Directions.Rigidity.SailRows

/-!
# A single integrable upper bound for all finite corrected determinants
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sail

open Filter MeasureTheory Set Mantle Plex Frost BandGap Orchard
open scoped Classical Topology
variable {μ ν ρ Λ : Measure ℂ} {σ : Measure ℝ} {S T U : Set ℂ}
  {Q H R L J : ℕ → Finset ℂ} {C α B b E M K W : ℝ} {v z x y : ℂ}
  {P D A : Finset ℂ} {a f g : ℂ → ℝ} {F : ℂ → ℂ} {l r φ : ℕ → ℕ}
  {ω : ℕ → ℂ → ℂ}

open Fekete Bearing Canopy Wiring
variable {n m k : ℕ} {u : ℂ → ℂ}

variable [IsFiniteMeasure μ]

def target (D A : Finset ℂ) (P H : Finset ℂ) (F : ℂ → ℂ)
    {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) (v : ℂ) :=
  Bearing.charge (D∪A) (Spire.signs D) v *
    (hankelOn (D∪A) v (signed P H (D∪A) (Spire.signs D) F v) m + Z).det

def scale (P : Finset ℂ) : ℝ := 1 / (Real.pi*(P.card:ℝ)^2)

theorem scale_pos (P : Finset ℂ) : 0≤scale P := by unfold scale;positivity

theorem scale_log (hn : (0:ℝ)<P.card) {z w : ℂ} (hz : z≠0) (hw : w≠0) :
    scale P * Real.log ‖z*w‖ =
      (Real.log ‖w‖ / (P.card:ℝ)^2 + Real.log ‖z‖ / (P.card:ℝ)^2) / Real.pi := by
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr hw),scale]
  field_simp
  ring

theorem finite_growth {R₀ : Finset ℂ} (hp : Regular (D∪A)) (hd : Disjoint D A)
    (ha : D∪A ⊆ P) (hb : ∀ x∈P, ‖x‖≤B) (hB : 0≤B)
    (hv : v.im≠0) (hk : ‖v‖≤K) (hm : m≤P.card)
    (hw : ∀ x∈D∪A, ‖signed P R₀ (D∪A) (Spire.signs D) F v x‖≤
      Real.exp (P.card*(M*light v))) (he : 0≤E) (hM : 0≤M)
    {Z : Matrix (Fin m) (Fin m) ℂ} (hz : Allowed P.card k E Z)
    (hn : (0:ℝ)<P.card) (ht : target D A P R₀ F Z v ≠ 0) :
    scale P * Real.log ‖target D A P R₀ F Z v‖ ≤
      ((2+M+2*(B*K+B)+E+K)/Real.pi)*light v := by
  have hK := (norm_nonneg _).trans hk
  have hdet := finite_bound
    (fun x hx => projected_norm (hb x (ha hx)) hk) (Finset.card_le_card ha) hm hw he
    (by positivity) hM hz
  have hc := charge_bound hp hd ha hv hk
  unfold target at ht ⊢
  have hd' := right_ne_zero_of_mul ht
  have hd'' := (Real.log_le_iff_le_exp (norm_pos_iff.mpr hd')).mpr hdet
  rw [scale_log hn (charge_ne hv _ _) hd',div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  rw [add_mul]
  apply add_le_add
  · exact (div_le_iff₀' (by positivity)).mpr hd''
  exact ((div_le_iff₀' (by positivity)).mpr hc).trans
    (le_mul_of_one_le_right hK (light_one v))

omit [IsFiniteMeasure μ] in
theorem portion_le (h : Cloud atTop Q R μ C α B) (hb : Portion Q l b) (hl : b<1) :
    ∀ᶠ i in atTop, l i ≤ (Q i).card := by
  filter_upwards [hb.eventually (ge_mem_nhds hl),h.card_pos] with i hi hn
  have ht : (l i:ℝ) ≤ (Q i).card := (div_le_one hn).mp hi
  exact_mod_cast ht

theorem uniform_growth (h : Patch Q H (fun i => L i ∪ J i) μ Λ a g
      (fun i => Spire.signs (L i)) C α B)
    (hp : ∀ᶠ i in atTop, Regular (Q i)) (hd : ∀ᶠ i in atTop, Disjoint (L i) (J i))
    (hf : Continuous F) (hk : 0≤K) (he : 0≤E) (hb : Portion Q l b) (hl : b<1) :
    ∃ M : ℝ, ∀ᶠ i in atTop,
      ∀ {k : ℕ} {Z : Matrix (Fin (l i)) (Fin (l i)) ℂ}, Allowed (Q i).card k E Z →
      ∀ v : ℂ, v.im≠0 → ‖v‖≤K → target (L i) (J i) (Q i) (H i) F Z v ≠ 0 →
        scale (Q i) * Real.log ‖target (L i) (J i) (Q i) (H i) F Z v‖ ≤ M*light v := by
  obtain ⟨M,hM,hm⟩ := signed_upper h hk hf
  refine ⟨(2+M+2*(B*K+B)+E+K)/Real.pi,?_⟩
  filter_upwards [hp,hd,h.domain.sub,h.points.bound,h.points.card_pos,
    portion_le h.points hb hl,hm] with i hi hj hs hu hn hL hW k Z hZ v hv hw ht
  exact finite_growth (Spire.subset_regular hi hs) hj hs hu h.positive.le hv hw hL
    (fun x hx => hW x hx v hv hw) he hM hZ hn ht

end Sail

end Directions
