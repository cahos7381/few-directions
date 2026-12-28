module

public import Directions.Classification.Escape28Add

/-!
# Removing a vanishing fraction controls all spatial scales simultaneously

The count around each retained point still includes every other original point.
-/

@[expose] public section
noncomputable section

open Finset Complex MeasureTheory Filter
open scoped Classical Topology

namespace Directions.BandGap.Escape28

variable {n a p j J J₀ k C : ℕ} {ρ B c q : ℝ} {P : Finset ℂ} {x y : ℂ}

def others (P : Finset ℂ) (r : ℝ) (x : ℂ) := (node P r x).erase x

def peak (n p j : ℕ) := max (rate n j) (p*j)

def kept (P : Finset ℂ) (ρ : ℝ) (p J : ℕ) :=
  P.filter fun x => ∀ j ≥ J,
    2^peak P.card p j * (others P (mesh ρ j) x).card ≤ P.card

theorem cutoff_index (n : ℕ) (hp : 0 < p) :
    ∃ j : ℕ, n ≤ 2^(6*p*j) ∧ ∀ i, n < 2^(6*p*i) → j ≤ i := by
  have he : ∃ j : ℕ, n ≤ 2^(6*p*j) :=
    ⟨n,Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by positivity)))⟩
  exact ⟨Nat.find he,Nat.find_spec he,fun i hi => Nat.find_min' he hi.le⟩

theorem good_middle (hx : x ∈ P) (hne : x ∉ rough P ρ p J)
    (hj : J ≤ j) (hp : p ≤ J) (hl : 16 ≤ J) (hn : 2^(6*p*j) ≤ P.card) :
    2^peak P.card p j * (others P (mesh ρ j) x).card ≤ P.card := by
  have hh : p*j ≤ 2^j := by
    linarith [Nat.mul_le_mul_right j (hp.trans hj),many_windows (hl.trans hj),
      Nat.zero_le (j^2)]
  have hr := rate_lower hh hn
  rw [peak,max_eq_left hr]
  have h₁ : x ∉ pile P ρ j := by
    intro h
    exact hne (mem_filter.mpr ⟨hx,j,hj,by rw [spikes,ite_eq_left hn]; exact h⟩)
  have h₂ : 2^rate P.card j*(node P (mesh ρ j) x).card < P.card :=
    lt_of_not_ge fun h => h₁ (mem_filter.mpr ⟨hx,h⟩)
  exact (Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _))).trans h₂.le

theorem good_fine (hC : 1 ≤ C) (hx : x ∈ P)
    (hne : x ∉ closeSet P (Real.exp (-(2:ℝ)^k))) (hk : k ≤ j) :
    others P (mesh (Real.exp (-(C:ℝ))) j) x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy,hn⟩ := mem_erase.mp hy
  obtain ⟨hp,hd⟩ := mem_node.mp hn
  rw [dist_comm,dist_eq_norm,mesh_exp] at hd
  refine hne (mem_filter.mpr ⟨hx,y,hp,hy.symm,hd.trans ?_⟩)
  rw [Real.exp_le_exp, neg_le_neg_iff]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hC))

theorem removed (hC : 1 ≤ C) (hp : p ≤ J) (hl : 16 ≤ J)
    (hk : ∀ i, P.card < 2^(6*p*i) → k ≤ i) :
    P \ kept P (Real.exp (-(C:ℝ))) p J ⊆
      rough P (Real.exp (-(C:ℝ))) p J ∪ closeSet P (Real.exp (-(2:ℝ)^k)) := by
  intro x hx
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  by_contra he
  rw [mem_union,not_or] at he
  apply hn
  refine mem_filter.mpr ⟨hx,?_⟩
  intro j hj
  rcases le_or_gt (2^(6*p*j)) P.card with hi|hi
  · exact good_middle hx he.1 hj hp hl hi
  rw [good_fine hC hx he.2 (hk j hi),card_empty,mul_zero]
  exact Nat.zero_le _

variable {S : ℕ → Finset ℂ} {μ Λ : Measure ℂ}

theorem Limit.trim (h : Limit S μ Λ B c) (hc : c < 2) (hp : 0 < p) :
    ∃ C : ℕ, 1 ≤ C ∧ ∃ J : ℕ, ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop,
      k*(S i \ kept (S i) (Real.exp (-(C:ℝ))) p J).card ≤ (S i).card := by
  obtain ⟨D,a,hD,ha,hf⟩ := h.fixed hc
  have ha' : 0 < a := by omega
  obtain ⟨C,hC,he⟩ := hf a ha'
  let q := Real.exp (-(C:ℝ))
  have hq : 0 < q := Real.exp_pos _
  obtain ⟨A,hA,hb⟩ := pick_base hq D a
  let ρ := Real.exp (-(A:ℝ))
  obtain ⟨J₀,hJ₀⟩ := h.fixed_piles hb.pos hb.unit
  let J := max J₀ (max 16 p)
  refine ⟨A,hA,J,?_⟩
  intro k hk
  let M := max J (max (16*a) (4*k))
  have hM : 4*k ≤ 2^M := (show 4*k ≤ M by unfold M; omega).trans Nat.lt_two_pow_self.le
  have hj : J ≤ M := le_max_left _ _
  have hfin : ∀ᶠ i in atTop, ∀ j ∈ Icc J M, pile (S i) ρ j = ∅ := by
    apply (eventually_all_finset _).mpr
    intro j hj
    exact hJ₀ j ((le_max_left _ _).trans (mem_Icc.mp hj).1)
  have hclose := h.close hc (show 0 < 2*k by positivity) (show 0 < 6*p by positivity)
  filter_upwards [he,hfin,hclose] with i hi hfi hcl
  have hfresh (j : ℕ) (hjm : M ≤ j) :
      2^j*(fresh (spikes (S i) ρ p) j).card ≤ (S i).card := by
    have h₁ : 16*a ≤ 2^j :=
      (show 16*a ≤ j by unfold M at hjm; omega).trans Nat.lt_two_pow_self.le
    exact fresh_bound hi.1 hD hi.2 hq hC hb hp (by unfold M J at hjm; omega)
      (by unfold M J at hjm; omega) h₁
  have hr := rough_bound hp hfresh hj (fun j h₁ h₂ => hfi j (mem_Icc.mpr ⟨h₁,h₂⟩))
  obtain ⟨l,hl,hl'⟩ := cutoff_index (S i).card hp
  have h₁ : ((S i).card:ℝ) ≤ ((2:ℝ)^l)^(6*p) := by
    rw [← pow_mul,mul_comm l]
    exact_mod_cast hl
  have h₂ := hcl _ (by positivity) h₁
  have hsub := removed hA (show p ≤ J by unfold J; omega)
    (show 16 ≤ J by unfold J; omega) hl'
  have hu := (card_le_card hsub).trans (card_union_le ..)
  have hd := Nat.mul_le_mul_right (rough (S i) ρ p J).card hM
  unfold ρ at hr hd
  linarith only [hr,hd,h₂,Nat.mul_le_mul_left k hu]

end Directions.BandGap.Escape28
