module

public import Addenda.Asymptotics.Power28Growth

/-!
# Disjoint windows controlled after every prescribed enlargement
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

variable {P D T : Finset ℂ} {q t r ρ : ℝ} {a b i j w : ℕ} {d : ℂ}

def dilate (t r : ℝ) (j : ℕ) := t/(r^(j+1))^2

def Gradual (D T : Finset ℂ) (q t r : ℝ) (i : ℕ) : Prop :=
  ∀ d ∈ T, ∀ j ≤ i, (node D (4*dilate t r j) d).card ≤
    2^(j+1)*(node D (t/q^2) d).card

theorem enlarged (hr : 0 < r) (hu : 16*r ≤ 1) (hj : j ≤ i) :
    4*dilate (tooth r (i+1)) r j ≤ tooth r (i-j) := by
  have hp := pow_pos hr (j+1)
  have hs := pow_le_pow_of_le_one hr.le (by linarith : r ≤ 1)
    (show 1 ≤ j+1 by omega)
  rw [pow_one] at hs
  have he : tooth r (i+1) = tooth r (i-j)*(r^(j+1))^4 := by
    unfold tooth
    rw [← pow_mul,← pow_add]
    congr 1
    omega
  have hsmall : 4*(r^(j+1))^2 ≤ 1 := by nlinarith
  unfold dilate
  rw [he,mul_div_assoc',div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ tooth r (i-j)*(r^(j+1))^2 from mul_nonneg (pow_pos hr _).le (by positivity))]

theorem quiet {D : Finset ℂ} (h : ¬jump (sizeAt D (tooth r) d) ρ i) (hj : j ≤ i)
    (hr : 0 < r) (hu : 16*r ≤ 1) :
    ((node D (4*dilate (tooth r (i+1)) r j) d).card:ℝ) ≤
      ρ^(j+1)*(node D (tooth r (i+1)) d).card := by
  have hs := Nat.cast_le (α := ℝ) |>.mpr
    (card_le_card (node_mono D d (enlarged hr hu hj)))
  refine hs.trans ?_
  rw [show j+1=i+1-(i-j) by omega]
  exact le_of_not_gt fun h' => h ⟨i-j,by omega,h'⟩

theorem change_radius (h : Size r t) (hr : r ≤ q) (hu : 16*q ≤ 1) :
    Size q t :=
  ⟨h.pos.trans_le hr,hu,h.start,h.tiny.trans hr,h.square.trans
    (pow_le_pow_left₀ h.pos.le hr _)⟩

theorem quiet_pack (D : Finset ℂ) (hr : 0 < r) (hrq : r ≤ q) (hu : 16*q ≤ 1)
    (ha : 0 < a) (hw : 0 < w) (hd : D.card ≤ 2^w) (M : ℕ) :
    ∃ i ∈ Ico M (M+(4*a)*(4*a*w)), ∃ T ⊆ D,
      let t := tooth r (i+1)
      Size q t ∧ BandGap.Apart T (t/q^2) ∧
      Gradual D T q t r i ∧ a*(D \ caps D T t).card ≤ D.card := by
  let b := 4*a
  let ρ := 1+(b:ℝ)⁻¹
  let v := sizeAt D (tooth r)
  have hb : 0 < b := by unfold b; positivity
  have hρ : 1 < ρ := lt_add_of_pos_right _ (by positivity)
  have hm : ρ ≤ 2 := by
    have hp : 1 ≤ (b:ℝ) := by exact_mod_cast hb
    unfold ρ
    linarith [(inv_le_one_of_one_le₀ hp)]
  have hru : 16*r ≤ 1 := by linarith
  have hv (d) (_ : d ∈ D) : Antitone (v d) :=
    size_anti _ (fun _ _ h => pow_le_pow_of_le_one hr.le (by linarith : r ≤ 1) (by omega)) d
  have hlo (d) (h : d ∈ D) (k : ℕ) : 1 ≤ v d k := by
    have h₁ : 1 ≤ (node D (tooth r k) d).card :=
      card_pos.mpr ⟨d,mem_node.mpr ⟨h,by rw [dist_self]; exact (pow_pos hr _).le⟩⟩
    change 1 ≤ ((node D (tooth r k) d).card:ℝ)
    exact_mod_cast h₁
  have hhi (d) (_ : d ∈ D) : v d 0 ≤ ρ^(b*w) := by
    rw [pow_mul]
    refine le_trans (b := (2:ℝ)^w) ?_ (pow_le_pow_left₀ (by norm_num) (growth_unit hb) _)
    change ((node D (tooth r 0) d).card:ℝ) ≤ _
    exact_mod_cast (card_le_card (filter_subset _ _)).trans hd
  obtain ⟨i,hi,hbad⟩ := pick D v hv hρ hlo hhi (show 0 < b*(b*w) by positivity)
    (show b*(D.card*(b*w)) ≤ b*(b*w)*D.card by ring_nf; exact Nat.le_refl _) M
  let A := D \ jumps D v ρ i
  let t := tooth r (i+1)
  have hA : A ⊆ D := sdiff_subset
  have hs : Size q t := change_radius (tooth_size hr hru _) hrq hu
  have h₁ : t ≤ t/q^2 := by linarith [hs.scale,hs.start]
  have h₂ : t/q^2 ≤ dilate t r 0 := by
    unfold dilate
    rw [zero_add,pow_one]
    exact div_le_div_of_nonneg_left hs.start.le (by positivity) (pow_le_pow_left₀ hr.le hrq _)
  have hj (d) (hd : d ∈ A) : ¬jump (v d) ρ i := fun h =>
    (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨hA hd,h⟩)
  have hg (d) (hd : d ∈ A) :
      ((node D (4*dilate t r 0) d).card:ℝ) ≤ (1+(b:ℝ)⁻¹)*(node D t d).card := by
    simpa only [zero_add,pow_one] using quiet (hj d hd) (Nat.zero_le i) hr hru
  obtain ⟨T,hT,hsep,hloss⟩ := tighten hA hs.start h₁
    (show 2*(t/q^2) ≤ 4*dilate t r 0 by linarith [hs.start]) hb hg
  refine ⟨i,hi,T,hT.trans hA,hs,hsep,?_,?_⟩
  · intro d h j hji
    have hp := quiet (hj d (hT h)) hji hr hru
    have hm' := mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hρ.le) hm (j+1))
      (Nat.cast_le (α := ℝ) |>.mpr (card_le_card (node_mono D d h₁)))
      (by positivity) (by positivity)
    exact_mod_cast hp.trans hm'
  · have hsub : D \ caps D T t ⊆ jumps D v ρ i ∪ (A \ caps D T t) := by
      intro d hd
      obtain ⟨hw,hc⟩ := mem_sdiff.mp hd
      exact mem_union.mpr ((em _).imp_right fun h => mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw,h⟩,hc⟩)
    have hc := (card_le_card hsub).trans (card_union_le ..)
    unfold b at hloss hbad
    linarith only [Nat.mul_le_mul_left a hc,hbad,hloss,Nat.zero_le D.card]

end Directions.BandGap.Escape28.Power28

