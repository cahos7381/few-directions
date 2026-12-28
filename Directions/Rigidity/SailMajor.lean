module

public import Directions.Rigidity.SailMirror

/-!
# Upper bounds for the angular products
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

theorem light_one (v : ℂ) : 1 ≤ light v :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem light_pos (v : ℂ) : 0 < light v := one_pos.trans_le (light_one v)

theorem kernel_bound (hv : v.im≠0) (hk : ‖v‖≤K) (hz : ‖z‖=1) :
    Bearing.kernel v z ≤ K := by
  have ha : ‖v+I‖≤K+1 := by simpa using (norm_add_le v I).trans (add_le_add hk le_rfl)
  have hb : ‖v-I‖≤K+1 := by simpa using (norm_sub_le v I).trans (add_le_add hk le_rfl)
  refine (Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (form_ne hv hz))).trans ?_
  rw [Bearing.form,norm_div]
  have ht := norm_add_le ((v+I)*z) (v-I)
  rw [norm_mul,hz,mul_one] at ht
  norm_num
  linarith only [ha,hb,ht]

theorem factor_bound (hp : directionRatio P ≤ 2) (hn : (0:ℝ)<P.card)
    (hv : v.im≠0) (hk : ‖v‖≤K) :
    Real.log ‖factor P v‖ / P.card ≤ 2*K := by
  have hK := (norm_nonneg _).trans hk
  rw [factor,norm_prod,Real.log_prod
    (fun _ hd => norm_ne_zero_iff.mpr (form_ne hv (norm_direction hd)))]
  have he := sum_le_card_nsmul (codes P) (Bearing.kernel v) K
    (fun _ hd => kernel_bound hv hk (norm_direction hd))
  rw [nsmul_eq_mul] at he
  rw [directionRatio,div_le_iff₀ hn] at hp
  apply (div_le_iff₀ hn).mpr
  exact he.trans ((mul_le_mul_of_nonneg_right hp hK).trans_eq (by ring))

theorem charge_bound (hp : Regular (D∪A)) (hd : Disjoint D A)
    (ha : D∪A ⊆ P) (hv : v.im≠0) (hk : ‖v‖≤K) :
    Real.log ‖Bearing.charge (D∪A) (Spire.signs D) v‖ ≤ (P.card:ℝ)^2*K := by
  have hK := (norm_nonneg _).trans hk
  have hb (U : Finset ℂ) (hu : U ⊆ P) :
      ∑ e ∈ U.offDiag, Bearing.kernel v (wrap (Directions.slope e.1 e.2)) ≤
        (P.card:ℝ)^2*K := by
    have he := sum_le_card_nsmul U.offDiag
      (fun e => Bearing.kernel v (wrap (Directions.slope e.1 e.2))) K
      (fun _ _ => kernel_bound hv hk (wrap_norm _))
    rw [nsmul_eq_mul] at he
    apply he.trans
    apply mul_le_mul_of_nonneg_right _ hK
    have hu' : U.offDiag ⊆ P ×ˢ P := fun e he => by
      obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp he
      exact mem_product.mpr ⟨hu h₁,hu h₂⟩
    have hh := Finset.card_le_card hu'
    rw [card_product,←sq] at hh
    exact_mod_cast hh
  rw [charge_log hv]
  have hi := jamison_signed_measure hp hd (fun d => Bearing.kernel v (wrap d))
  linarith only [hi,hb D (subset_union_left.trans ha),hb A (subset_union_right.trans ha)]

end Sail

end Directions
