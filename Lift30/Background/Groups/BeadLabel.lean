module

public import Lift30.Background.Groups.BeadTotal

/-!
# Exact counts for an arbitrary prescribed unordered pair of labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Neck

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
def withPair (N : ℕ) (a b : ℂ) := (roots N).powerset.filter fun S =>
  Border S N ∧ absent S N={a,b}

theorem with_mem : S∈withPair N a b ↔ Border S N ∧ absent S N={a,b} := by
  rw [withPair,mem_filter,mem_powerset]
  exact and_iff_right_of_imp fun h => h.1.sub

theorem square_label (e : Border S (2*l)) (ha : a∈absent S (2*l)) : a∈roots l := by
  obtain ⟨x,hx,rfl⟩ := e.owner ha
  have hp := e.pos
  rw [mem_roots (by omega),←sq,←pow_mul]
  exact (mem_roots hp).mp (e.sub hx)

theorem square_root (hl : 0<l) (ha : a∈roots l) : ∃ x∈roots (2*l), x^2=a := by
  obtain ⟨x,hx⟩ := root_exists (by decide : 0<2) (unit_ne (roots_unit hl ha))
  refine ⟨x,(mem_roots (by omega)).mpr ?_,hx⟩
  rw [pow_mul,hx]
  exact (mem_roots hl).mp ha

theorem with_ne (h : S∈withPair N a b) : a≠b := by
  obtain ⟨e,he⟩ := with_mem.mp h
  rintro rfl
  have := e.two
  simp [he] at this

theorem label_pair (hl : 0<l) (ha : a∈roots l) (hd : d∈oddOrders l)
    (hg : IsPrimitiveRoot δ d) :
    (withPair (2*l) a (a*δ)).card=2^(l/d-1) := by
  obtain ⟨x,hx,rfl⟩ := square_root hl ha
  have hn := unit_ne (roots_unit (by omega) hx)
  obtain ⟨hr,hN,h,ho⟩ := order_data hd
  have he : withPair (2*l) (x^2) (x^2*δ)=(family (2*l) δ).image (shift x) := by
    ext S
    rw [with_mem,mem_image]
    constructor
    · rintro ⟨e,he⟩
      have ha : x*x∈absent S (2*l) := by simp [he,sq]
      have hb : x^2*δ∈absent S (2*l) := by simp [he]
      have ht := e.fixed ha hx rfl
      have hf := e.scale ht ha hb (by rw [←sq];exact with_ne (with_mem.mpr ⟨e,he⟩))
      rw [←sq,mul_div_cancel_left₀ _ (pow_ne_zero 2 hn)] at hf
      exact ⟨_,mem_family.mpr ⟨cut_border e.large hf,cut_gaps e.large hf⟩,
        by rw [shift_comp,mul_inv_cancel₀ hn,shift_one]⟩
    rintro ⟨T,ht,rfl⟩
    rw [hN] at hx ht ⊢
    have f := (pair_iff hr h ho hg).mpr (mem_family.mp ht)
    exact ⟨scale_border f.border hx,scale_pair f hx⟩
  have hi : Function.Injective (shift x) := Function.LeftInverse.injective (shift_back hn)
  rw [he,card_image_of_injective _ hi,hN,count_family hr h ho hg]

theorem label_valid (h : S∈withPair (2*l) a b) :
    a∈roots l ∧ orderOf (b/a)∈oddOrders l := by
  obtain ⟨e,he⟩ := with_mem.mp h
  have ha : a∈absent S (2*l) := by simp [he]
  have hb : b∈absent S (2*l) := by simp [he]
  obtain ⟨ho,hd,hv⟩ := e.ratio ha hb (with_ne h)
  have hp := e.pos
  exact ⟨square_label e ha,odd_mem.mpr ⟨(Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hv,
    by omega,hd,ho⟩⟩

theorem prescribed (hl : 0<l) (a b : ℂ) :
    (withPair (2*l) a b).card=
      if a∈roots l ∧ orderOf (b/a)∈oddOrders l then 2^(l/orderOf (b/a)-1) else 0 := by
  split
  · rename_i h
    have ht := label_pair hl h.1 h.2 (IsPrimitiveRoot.orderOf (b/a))
    rwa [mul_div_cancel₀ _ (unit_ne (roots_unit hl h.1))] at ht
  rename_i h
  exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun _ hs => h (label_valid hs))

end Turn.Neck

end Directions
