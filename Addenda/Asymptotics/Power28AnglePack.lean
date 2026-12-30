module

public import Addenda.Asymptotics.Power28Thin

/-!
# Selecting a window stage with actual edges as weights
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {ι : Type*} {P D T : Finset ℂ} {q r t : ℝ} {w j i l : ℕ} {d : ℂ}

def factor : ℝ := 1+((4:ℕ):ℝ)⁻¹

theorem factor_price (j : ℕ) : factor^(j+2) ≤ (2:ℝ)^(j+1) := by
  have hm : factor^j ≤ (2:ℝ)^j := pow_le_pow_left₀ (by norm_num [factor]) (by norm_num [factor]) _
  rw [pow_add,pow_succ 2]
  exact mul_le_mul hm (by norm_num [factor]) (by positivity) (by positivity)

theorem shifted (h : ¬jump (sizeAt D (tooth r) d) factor (i+1)) (hj : j ≤ i)
    (hr : 0 < r) (hu : 16*r ≤ 1) :
    (node D (4*dilate (tooth r (i+1)) r j) d).card ≤
      2^(j+1)*(node D (tooth r (i+1+1)) d).card := by
  have hs := Nat.cast_le (α := ℝ) |>.mpr
    (card_le_card (node_mono D d (enlarged hr hu hj)))
  have hh : ((node D (tooth r (i-j)) d).card:ℝ) ≤
      factor^(j+2)*((node D (tooth r (i+1+1)) d).card:ℝ) := by
    rw [show j+2=i+1+1-(i-j) by omega]
    exact le_of_not_gt fun h' => h ⟨i-j,by omega,h'⟩
  exact_mod_cast ((hs.trans hh).trans
    (mul_le_mul_of_nonneg_right (factor_price j) (by positivity)))

theorem inner_small (hr : 0 < r) (hu : 16*r ≤ 1) (i : ℕ) :
    2*tooth r (i+1) ≤ tooth r i := by
  have hh := tooth_ratio hr i
  rw [← hh,le_div_iff₀ (by positivity)]
  have h := pow_le_pow_of_le_one hr.le (by linarith : r ≤ 1) (show 1 ≤ 4 by decide)
  rw [pow_one] at h
  have hp : 0 < tooth r (i+1) := pow_pos hr _
  linarith only [mul_le_mul_of_nonneg_left (by linarith : 2*r^4 ≤ 1) hp.le]

theorem angle_pick [DecidableEq ι] (E : Finset ι) (f : ι → ℂ) (he : E.image f ⊆ D)
    (hr : 0 < r) (hu : 16*r ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (hl : r^(l+1) ≤ q) (hl' : l ≤ w) (hw : 0 < w) (hd : D.card ≤ 2^(3*w)) :
    ∃ i, w ≤ i ∧ i < 25*w ∧ ∃ T ⊆ E.image f,
      let t := tooth r (i+1)
      BandGap.Apart T (t/q^2) ∧ Gradual D T q t r i ∧
      E.card ≤ 2*(2^(l+1))^2*(T.biUnion (assigned E f t)).card := by
  let v := fun e => sizeAt D (tooth r) (f e)
  have hv (e) (_ : e ∈ E) : Antitone (v e) :=
    size_anti _ (fun _ _ h => pow_le_pow_of_le_one hr.le (by linarith : r ≤ 1) (by omega)) (f e)
  have hlo (e) (h : e ∈ E) (k : ℕ) : 1 ≤ v e k := by
    have h₁ : 1 ≤ (node D (tooth r k) (f e)).card :=
      card_pos.mpr ⟨_,mem_node.mpr
        ⟨he (mem_image_of_mem _ h),by rw [dist_self]; exact (pow_pos hr _).le⟩⟩
    change 1 ≤ ((node D (tooth r k) (f e)).card:ℝ)
    exact_mod_cast h₁
  have hhi (e) (_ : e ∈ E) : v e 0 ≤ factor^(4*(3*w)) := by
    rw [pow_mul]
    refine le_trans (b := (2:ℝ)^(3*w)) ?_ (pow_le_pow_left₀
      (by norm_num) (growth_unit (by decide : 0 < 4)) _)
    change ((node D (tooth r 0) (f e)).card:ℝ) ≤ _
    exact_mod_cast (card_le_card (filter_subset _ _)).trans hd
  obtain ⟨m,hm,hbad⟩ := pick E v hv (by norm_num [factor] : 1 < factor) hlo hhi
    (show 0 < 24*w by positivity)
    (show 2*(E.card*(4*(3*w))) ≤ 24*w*E.card by ring_nf; exact Nat.le_refl _) (w+1)
  have hm' := mem_Ico.mp hm
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  let F := E \ jumps E v factor (i+1)
  let t := tooth r (i+1)
  let z := tooth r (i+1+1)
  have hFE : F ⊆ E := sdiff_subset
  have hF : F.image f ⊆ E.image f := image_mono f hFE
  have hcard : E.card ≤ 2*F.card := by
    change 2*(jumps E v factor (i+1)).card ≤ E.card at hbad
    unfold F
    rw [card_sdiff_of_subset (show jumps E v factor (i+1) ⊆ E from filter_subset _ _)]
    omega
  have ht : 0 < t := pow_pos hr _
  have hz : 0 < z := pow_pos hr _
  have hzt : 2*z ≤ t := inner_small hr hu (i+1)
  have htq : t ≤ t/q^2 :=
    (le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right ht.le (pow_le_one₀ hq.le hq'))
  have hier (d) (hd : d ∈ F.image f) (j : ℕ) (hj : j ≤ i) :
      (node D (4*dilate t r j) d).card ≤ 2^(j+1)*(node D z d).card := by
    obtain ⟨e,he',rfl⟩ := mem_image.mp hd
    exact shifted (fun h => (mem_sdiff.mp he').2
      (mem_filter.mpr ⟨hFE he',h⟩)) hj hr hu
  have hg (d) (hd : d ∈ F.image f) :
      (node D (4*(t/q^2)) d).card ≤ 2^(l+1)*(node D z d).card := by
    have he : t/q^2 ≤ dilate t r l :=
      div_le_div_of_nonneg_left ht.le (by positivity) (pow_le_pow_left₀ (by positivity) hl _)
    exact (card_le_card (node_mono D d (mul_le_mul_of_nonneg_left he (by norm_num)))).trans
      (hier _ hd l (by omega))
  obtain ⟨T,hT,hsep,hweight⟩ := weighted F f (hF.trans he) hz hzt htq hg
  refine ⟨i,by omega,by omega,T,hT.trans hF,hsep,?_,?_⟩
  · intro d hd j hj
    exact (hier _ (hT hd) j hj).trans (Nat.mul_le_mul_left _
      (card_le_card (node_mono _ _ (show z ≤ t/q^2 by linarith))))
  · have hsub : T.biUnion (assigned F f t) ⊆ T.biUnion (assigned E f t) :=
      biUnion_mono fun _ _ => filter_subset_filter _ hFE
    exact hcard.trans ((Nat.mul_le_mul_left 2 (hweight.trans
      (Nat.mul_le_mul_left _ (card_le_card hsub)))).trans_eq (by ring))

end Directions.BandGap.Escape28.Power28

