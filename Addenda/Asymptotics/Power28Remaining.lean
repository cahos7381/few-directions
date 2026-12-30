module

public import Addenda.Asymptotics.Power28Peel

/-!
# All-radius control on the retained direction labels and the discarded edge cost
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open Filter
open scoped Topology

variable {P S : Finset ℂ} {ρ r η α B : ℝ} {b j J H K : ℕ} {d : ℂ}

def spared (P : Finset ℂ) (ρ : ℝ) (b J H K : ℕ) :=
  (popular P b \ trouble P ρ b J).filter fun d =>
    (node (codes P) ((P.card:ℝ)^H)⁻¹ d).card ≤ K

theorem spared_sub (P : Finset ℂ) (ρ : ℝ) (b J H K : ℕ) :
    spared P ρ b J H K ⊆ codes P :=
  (filter_subset _ _).trans (sdiff_subset.trans (filter_subset _ _))

theorem omitted_cover (P : Finset ℂ) (ρ : ℝ) (b J H K : ℕ) :
    visits P (codes P \ spared P ρ b J H K) ⊆
    visits P (codes P \ popular P b) ∪ visits P (trouble P ρ b J) ∪
      busy P ((P.card:ℝ)^H)⁻¹ K := by
  intro e he
  obtain ⟨he,hd⟩ := mem_filter.mp he
  obtain ⟨hd,hn⟩ := mem_sdiff.mp hd
  by_cases hp : edgeCode e ∈ popular P b
  · by_cases ht : edgeCode e ∈ trouble P ρ b J
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he,ht⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨he,lt_of_not_ge fun hh =>
      hn (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp,ht⟩,hh⟩)⟩)
  exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨he,mem_sdiff.mpr ⟨hd,hp⟩⟩))

theorem omitted_visits (hg : General P) (hcap : (codes P).card ≤ 2*P.card)
    (ht : b*(trouble P ρ b J).card ≤ P.card)
    (hb : b*(busy P ((P.card:ℝ)^H)⁻¹ K).card ≤ P.card^2) :
    b*(visits P (codes P \ spared P ρ b J H K)).card ≤ 4*P.card^2 := by
  have hh := ((card_le_card (omitted_cover P ρ b J H K)).trans (card_union_le ..)).trans
    (Nat.add_le_add_right (card_union_le ..) _)
  linarith only [Nat.mul_le_mul_left b hh,unpopular_cost hcap b,hb,Nat.mul_le_mul_left P.card ht,
    Nat.mul_le_mul_left b (visits_size hg (trouble P ρ b J))]

theorem mesh_limit (hp : 0 < ρ) (hu : ρ < 1) :
    Tendsto (mesh ρ) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hu).comp
    (tendsto_atTop_mono (f := id) (fun _ => Nat.lt_two_pow_self.le) tendsto_id)

theorem consecutive (hp : 0 < ρ) (hu : ρ < 1) (hr : 0 < r) (hm : r ≤ mesh ρ (J+1)) :
    ∃ j ≥ J+1, mesh ρ (j+1) < r ∧ r ≤ mesh ρ j := by
  have he : ∃ j : ℕ, mesh ρ j < r := ((mesh_limit hp hu).eventually_lt_const hr).exists
  have hh := Nat.find_spec he
  have hi : J+1 < Nat.find he := lt_of_not_ge fun h => hh.not_ge
    (hm.trans (pow_le_pow_of_le_one hp.le hu.le (Nat.pow_le_pow_right (by decide) h)))
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by omega)
  rw [hj] at hh
  exact ⟨j,by omega,hh,le_of_not_gt (Nat.find_min he (show j < Nat.find he by omega))⟩

theorem inverse_mesh (he : (ρ^2)^η = (2:ℝ)⁻¹) (j : ℕ) :
    (mesh ρ (j+1))^η = (divisor j:ℝ)⁻¹ := by
  have hh : mesh ρ (j+1) = (ρ^2)^(2^j) := by
    unfold mesh
    rw [pow_succ',pow_mul]
  rw [hh,← Real.rpow_natCast_mul (sq_nonneg _),mul_comm (↑(2^j:ℕ):ℝ) η,
    Real.rpow_mul_natCast (sq_nonneg _),he,inv_pow]
  simp [divisor]

theorem divisor_control (hp : 0 < ρ) (hη : 0 < η)
    (he : (ρ^2)^η = (2:ℝ)⁻¹) (hr : mesh ρ (j+1) ≤ r) :
    1 ≤ (divisor j:ℝ)*r^η := by
  have h₁ := Real.rpow_le_rpow (show 0 ≤ mesh ρ (j+1) from (pow_pos hp _).le) hr hη.le
  rw [inverse_mesh he] at h₁
  have hd : 0 < (divisor j:ℝ) := by exact_mod_cast divisor_pos j
  exact (mul_inv_cancel₀ hd.ne').symm.le.trans (mul_le_mul_of_nonneg_left h₁ hd.le)

theorem spared_at (hfit : MeshFit B ρ α H) (hη : 0 < η)
    (he : (ρ^2)^η = (2:ℝ)⁻¹) (hp : 0 < P.card)
    (hcap : (codes P).card ≤ 2*P.card)
    (hd : d ∈ spared P ρ b J H K) (hr : 0 < r) :
    ((node (spared P ρ b J H K) r d).card:ℝ) ≤
      K+2*(divisor J:ℝ)*P.card*r^η := by
  let S := spared P ρ b J H K
  have hh : S ⊆ popular P b := (filter_subset _ _).trans sdiff_subset
  have hr' : 0 ≤ r^η := Real.rpow_nonneg hr.le _
  rcases le_or_gt (mesh ρ (J+1)) r with hm|hm
  · have hcount := (card_le_card ((filter_subset (fun e => dist d e ≤ r) S).trans
      (spared_sub ..))).trans hcap
    have hc : ((node S r d).card:ℝ) ≤ 2*P.card := by exact_mod_cast hcount
    change ((node S r d).card:ℝ) ≤ _
    linarith only [hc,Nat.cast_nonneg (α := ℝ) K,
      mul_le_mul_of_nonneg_right (divisor_control hfit.pos hη he hm)
        (show 0 ≤ (P.card:ℝ) by positivity)]
  obtain ⟨j,hj,h₁,h₂⟩ := consecutive hfit.pos hfit.small hr hm.le
  rcases le_or_gt ((divisor j)^8) P.card with hn|hn
  · have hne : d ∉ concentrated P ρ b j :=
      fun hc => (mem_sdiff.mp (mem_filter.mp hd).1).2 (covered_levels hj hc)
    have hq := free_at (hh hd) hne hn
    have hsub : node S r d ⊆ node (popular P b) (mesh ρ j) d :=
      (node_mono S d h₂).trans (filter_subset_filter _ hh)
    have hv : (divisor j:ℝ)*((node S r d).card:ℝ) ≤ P.card := by
      exact_mod_cast (Nat.mul_le_mul_left _ (card_le_card hsub)).trans hq
    have hs := divisor_control hfit.pos hη he h₁.le
    have hJ : 1 ≤ 2*(divisor J:ℝ) := by
      exact_mod_cast (show 1 ≤ 2*divisor J by have := divisor_pos J; omega)
    change ((node S r d).card:ℝ) ≤ _
    linarith only [mul_le_mul_of_nonneg_right hs
        (show 0 ≤ ((node S r d).card:ℝ) by positivity),
      mul_le_mul_of_nonneg_right hv hr',
      mul_le_mul_of_nonneg_right hJ (show 0 ≤ (P.card:ℝ)*r^η by positivity),
      Nat.cast_nonneg (α := ℝ) K]
  · have hsub : node S r d ⊆ node (codes P) ((P.card:ℝ)^H)⁻¹ d :=
      (node_mono S d (h₂.trans (hfit.bottom hp hn))).trans (filter_subset_filter _ (spared_sub ..))
    have h₃ := (card_le_card hsub).trans (mem_filter.mp hd).2
    exact (Nat.cast_le.mpr h₃).trans (le_add_of_nonneg_right (by positivity))

end Directions.BandGap.Escape28.Power28

