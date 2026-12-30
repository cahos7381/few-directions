/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropOrder
/-!
# A genuine two-layer subset of the original configuration
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona
variable {t q : ℕ} {P : Finset ℂ} {x y z w : ℂ} {K : IntermediateField ℚ ℝ} {F : PlaneMap}

def layer (t : ℕ) (x : ℂ) := (roots t).image (fun u => u*x)

theorem layer_bound (ht : 0<t) (x : ℂ) : (layer t x).card ≤ t :=
  card_image_le.trans_eq (card_roots ht)

theorem layer_size (ht : 0<t) (hx : x≠0) : (layer t x).card = t := by
  rw [layer,card_image_of_injective _ (mul_left_injective₀ hx),card_roots ht]

theorem layer_sub (hp : Periodic P t) (hx : x∈P) : layer t x ⊆ P :=
  image_subset_iff.mpr fun u hu => hp u hu _ hx

theorem layer_disjoint (ht : 0<t) (h : y ∉ layer t x) :
    Disjoint (layer t x) (layer t y) := by
  apply disjoint_left.mpr
  intro z hx hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,he⟩ := mem_image.mp hy
  apply h
  exact mem_image.mpr ⟨_,mul_mem_roots ht (inv_mem_roots ht hv) hu,by
    rw [mul_assoc,←he,inv_mul_cancel_left₀ (unit_ne (roots_unit ht hv))]⟩

theorem layer_product (ht : 0<t) (hz : z ∈ layer t x) (hw : w ∈ layer t y) :
    -(z*w) ∈ layer t (-(x*y)) := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  exact mem_image.mpr ⟨u*v,mul_mem_roots ht hu hv,by ring⟩

theorem layer_count (ht : 0<t) (hu : UnitSet (layer t x ∪ layer t y)) :
    (lines (layer t x ∪ layer t y)).card ≤ 3*t := by
  have he : codes (layer t x ∪ layer t y) ⊆
      (layer t (-(x*x)) ∪ layer t (-(x*y))) ∪ layer t (-(y*y)) := by
    intro c hc
    obtain ⟨a,ha,b,hb,hn,rfl⟩ := mem_codes.mp hc
    rw [code_chord (hu _ ha) (hu _ hb) hn,mem_union,mem_union]
    rcases mem_union.mp ha with h₁|h₁ <;> rcases mem_union.mp hb with h₂|h₂
    · exact .inl (.inl (layer_product ht h₁ h₂))
    · exact .inl (.inr (layer_product ht h₁ h₂))
    · rw [mul_comm a b]
      exact .inl (.inr (layer_product ht h₂ h₁))
    exact .inr (layer_product ht h₁ h₂)
  rw [card_lines]
  exact (card_le_card he).trans ((card_union_le ..).trans
    ((Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add (layer_bound ht _) (layer_bound ht _))) (layer_bound ht _)).trans
        (by omega)))

theorem pair (ht : 0<t) (hu : UnitSet P) (hp : Periodic P t) (hn : t < P.card) :
    ∃ B ⊆ P, B.card = 2*t ∧ (lines B).card ≤ 3*t := by
  obtain ⟨x,hx⟩ := card_pos.mp (ht.trans hn)
  have hs := layer_size ht (unit_ne (hu x hx))
  have hy : ∃ y ∈ P, y ∉ layer t x := by
    by_contra! he
    exact hn.not_ge ((card_le_card (show P ⊆ layer t x from he)).trans_eq hs)
  obtain ⟨y,hy,he⟩ := hy
  have hl := union_subset (layer_sub hp hx) (layer_sub hp hy)
  refine ⟨_,hl,?_,layer_count ht (fun _ hz => hu _ (hl hz))⟩
  rw [card_union_of_disjoint (layer_disjoint ht he),hs,layer_size ht (unit_ne (hu y hy)),two_mul]

theorem realize_subset {B : Finset ℂ} (hb : B ⊆ P.image F) :
    ∃ A ⊆ P, A.image F = B ∧ A.card = B.card ∧ (lines A).card = (lines B).card := by
  let A := P.filter (fun x => F x ∈ B)
  have he : A.image F = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hb hx)
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hx⟩,rfl⟩
  exact ⟨A,filter_subset _ _,he,by rw [←he,card_image_of_injective _ F.injective],
    by rw [←he,card_lines_affine]⟩

theorem Full.pair [FiniteDimensional ℚ K] (h : Full P K q t F) (hq : 2 ≤ q) :
    ∃ A ⊆ P, A.card = 2*t ∧ (lines A).card ≤ 3*t := by
  have ht := h.large
  have hn : t < (P.image F).card := by
    rw [card_image_of_injective _ F.injective,h.size]
    have := Nat.mul_le_mul_right t hq
    omega
  obtain ⟨B,hB,hs,hb⟩ := Drop.pair (by omega) h.unit h.periodic hn
  obtain ⟨A,hA,_,ha,hl⟩ := realize_subset hB
  exact ⟨A,hA,ha.trans hs,hl.trans_le hb⟩

theorem second (h : Rank.Projection.Exclusion) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (P : Finset ℂ) (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K],
      General P → Over K P → N ≤ P.card →
      ((lines P).card:ℝ) ≤ 5/3*P.card →
      height P.card (Module.finrank ℚ K) ≤ 1/2 - ε →
      ∃ t : ℕ, P.card = 3*t ∧ (lines P).card = 5*t ∧ Even t ∧
        2*Module.finrank ℚ K = t.totient ∧
        ∃ A ⊆ P, A.card = 2*t ∧ (lines A).card ≤ 3*t := by
  obtain ⟨N,hN⟩ := full h (by decide : 0 < 2) hε
  refine ⟨N,?_⟩
  intro P K hK hg hp hn hm hd
  obtain ⟨t,F,hf⟩ := hN P K hg hp hn
    (by rw [show edge (2+1) = 5/3 by norm_num [edge]];exact hm) (by simpa using hd)
  exact ⟨t,hf.size,hf.directions,hf.even,hf.degree,hf.pair (by decide)⟩

end Directions.BandGap.Lift.Drop
