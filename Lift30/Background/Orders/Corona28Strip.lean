module

public import Lift30.Background.Orders.Corona28Mixed

/-!
# The central strip of the product

Let A be one phase class. The products AP occupy a strip.
The two extreme points give an injection of P minus A outside
this strip, so |AP| < |P|+|A|. Any two fibres of AP therefore
grow by less than |A| in total.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P A B S : Finset ℂ} {h k : ℕ} {a b l r : ℂ} {s t x y : ℝ}

def cell (P : Finset ℂ) (x : ℝ) := P.filter (fun z => phase z = x)

theorem mem_cell : a∈cell P x ↔ a∈P ∧ phase a=x := mem_filter

theorem cell_subset : cell P x ⊆ P := filter_subset _ _

theorem cell_unit (hu : UnitSet P) (x : ℝ) : UnitSet (cell P x) :=
  fun _ ha => hu _ (cell_subset ha)

theorem cell_nonempty : (cell P x).Nonempty ↔ x∈P.image phase := by
  simp [cell,Finset.Nonempty]

theorem cell_disjoint (hne : x≠y) (P : Finset ℂ) : Disjoint (cell P x) (cell P y) :=
  disjoint_left.mpr fun _ ha hb => hne ((mem_cell.mp ha).2.symm.trans (mem_cell.mp hb).2)

theorem cell_prod_subset (hu : UnitSet P) (s x : ℝ) :
    cell P s * cell P x ⊆ cell (P*P) (s+x) := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
  obtain ⟨ha,ha'⟩ := mem_cell.mp ha
  obtain ⟨hb,hb'⟩ := mem_cell.mp hb
  exact mem_cell.mpr ⟨mul_mem_mul ha hb,by rw [phase_mul (hu _ ha) (hu _ hb),ha',hb']⟩

theorem strip (hu : UnitSet P) (hm : (P*P).card < 2*P.card)
    (s : ℝ) : (cell P s * P).card < P.card + (cell P s).card := by
  have hn : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨l,hl,hlo⟩ := exists_min_image P phase hn
  obtain ⟨r,hr,hhi⟩ := exists_max_image P phase hn
  let f := fun z : ℂ => if phase z < s then z*l else z*r
  have hi : Set.InjOn f ↑(P \ cell P s) := by
    intro a ha b hb he
    replace ha := (mem_sdiff.mp ha).1
    replace hb := (mem_sdiff.mp hb).1
    unfold f at he
    split_ifs at he with h₁ h₂ h₃
    · exact mul_right_cancel₀ (unit_ne (hu _ hl)) he
    · have hp := congrArg phase he
      rw [phase_mul (hu _ ha) (hu _ hl),phase_mul (hu _ hb) (hu _ hr)] at hp
      linarith [hlo r hr]
    · have hp := congrArg phase he
      rw [phase_mul (hu _ ha) (hu _ hr),phase_mul (hu _ hb) (hu _ hl)] at hp
      linarith [hlo r hr]
    exact mul_right_cancel₀ (unit_ne (hu _ hr)) he
  have hd : Disjoint ((P \ cell P s).image f) (cell P s * P) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨b,hb,c,hc,he⟩ := mem_mul.mp hz'
    obtain ⟨ha,hna⟩ := mem_sdiff.mp ha
    obtain ⟨hb,hb'⟩ := mem_cell.mp hb
    have hne : phase a ≠ s := fun he => hna (mem_cell.mpr ⟨ha,he⟩)
    have hp := congrArg phase he
    rw [phase_mul (hu _ hb) (hu _ hc),hb'] at hp
    unfold f at hp
    split_ifs at hp with hk
    · rw [phase_mul (hu _ ha) (hu _ hl)] at hp
      linarith [hlo c hc]
    rw [phase_mul (hu _ ha) (hu _ hr)] at hp
    exact hne (le_antisymm (by linarith [hhi c hc]) (le_of_not_gt hk))
  have hs : (P \ cell P s).image f ∪ cell P s * P ⊆ P*P := by
    refine union_subset (image_subset_iff.mpr ?_) (mul_subset_mul cell_subset Subset.rfl)
    intro z hz
    unfold f
    split
    · exact mul_mem_mul (mem_sdiff.mp hz).1 hl
    exact mul_mem_mul (mem_sdiff.mp hz).1 hr
  have hc := card_le_card hs
  rw [card_union_of_disjoint hd,card_image_of_injOn hi] at hc
  have := card_sdiff_add_card_eq_card (cell_subset (P:=P) (x:=s))
  omega

theorem strip_pair (hu : UnitSet P) (hm : (P*P).card < 2*P.card)
    (hs : s∈P.image phase) (hne : x≠y) :
    (cell P s * cell P x).card + (cell P s * cell P y).card <
      (cell P x).card + (cell P y).card + (cell P s).card := by
  obtain ⟨a,ha⟩ := cell_nonempty.mpr hs
  obtain ⟨ha',he'⟩ := mem_cell.mp ha
  let C := cell P x ∪ cell P y
  have hsub : C ⊆ P := union_subset cell_subset cell_subset
  have hd₁ : Disjoint (cell P s * cell P x) (cell P s * cell P y) :=
    (cell_disjoint (show s+x ≠ s+y from fun e => hne (add_left_cancel e)) _).mono (cell_prod_subset hu _ _) (cell_prod_subset hu _ _)
  have hd₂ : Disjoint ((P \ C).image (·*a)) (cell P s * cell P x ∪ cell P s * cell P y) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    obtain ⟨hb,hnb⟩ := mem_sdiff.mp hb
    apply hnb
    rcases mem_union.mp hz' with hx|hy
    · have hp := (mem_cell.mp (cell_prod_subset hu _ _ hx)).2
      rw [phase_mul (hu _ hb) (hu _ ha'),he'] at hp
      exact mem_union.mpr (.inl (mem_cell.mpr ⟨hb,by linarith⟩))
    have hp := (mem_cell.mp (cell_prod_subset hu _ _ hy)).2
    rw [phase_mul (hu _ hb) (hu _ ha'),he'] at hp
    exact mem_union.mpr (.inr (mem_cell.mpr ⟨hb,by linarith⟩))
  have hsub' : (P \ C).image (·*a) ∪ (cell P s * cell P x ∪ cell P s * cell P y) ⊆ cell P s * P := by
    refine union_subset (image_subset_iff.mpr ?_) (union_subset
      (mul_subset_mul Subset.rfl cell_subset) (mul_subset_mul Subset.rfl cell_subset))
    intro z hz
    rw [mul_comm z a]
    exact mul_mem_mul ha (mem_sdiff.mp hz).1
  have hc := (card_le_card hsub').trans_lt (strip hu hm s)
  rw [card_union_of_disjoint hd₂,card_union_of_disjoint hd₁,shift_card _ (unit_ne (hu _ ha'))] at hc
  have hh := card_sdiff_add_card_eq_card hsub
  rw [show C.card = (cell P x).card + (cell P y).card from card_union_of_disjoint (cell_disjoint hne _)] at hh
  omega

end Directions.Corona
