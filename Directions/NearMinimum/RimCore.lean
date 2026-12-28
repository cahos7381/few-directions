module

public import Directions.NearMinimum.RimNormalize

/-!
# The distinguished coset

Let d denote the oriented ratio of the square roots of the two
missing products. Write k = ord(d). In the subgroup of order k
a canonical signed selection is d times the first k powers of −d.
It starts at d and ends at 1. Its products avoid both 1 and d².
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace EvenRim

open Pentagon Phase

variable {a k : ℕ} {d x y s : ℂ} {f : ℂ → Bool}

structure Step (a : ℕ) (d : ℂ) (k : ℕ) : Prop where
  odd : Odd a
  top : d ∈ upper a
  prim : IsPrimitiveRoot d k
  dvd : k ∣ a
  smallOdd : Odd k
  big : 3 ≤ k

theorem step (ho : Odd a) (ht : d ∈ upper a) : Step a d (orderOf d) := by
  have hv := orderOf_dvd_of_pow_eq_one ((mem_roots ho.pos).mp (top_mem ht))
  have hk : Odd (orderOf d) := by
    obtain ⟨b,he⟩ := hv
    rw [he] at ho
    exact (Nat.odd_mul.mp ho).1
  refine ⟨ho,ht,IsPrimitiveRoot.orderOf d,hv,hk,?_⟩
  have hn : orderOf d ≠ 1 := by
    intro h
    exact top_ne ht (by simpa [h] using pow_orderOf_eq_one d)
  rw [Nat.odd_iff] at hk
  omega

theorem Step.nz (h : Step a d k) : d ≠ 0 := h.prim.ne_zero h.smallOdd.pos.ne'

theorem Step.inside (h : Step a d k) : d ∈ roots k :=
  (mem_roots h.smallOdd.pos).mpr h.prim.pow_eq_one

theorem Step.sub (h : Step a d k) (hx : x ∈ roots k) : x ∈ roots a := by
  rw [mem_roots h.odd.pos]
  obtain ⟨r,he⟩ := h.dvd
  rw [he,pow_mul,(mem_roots h.smallOdd.pos).mp hx,one_pow]

theorem Step.generator (h : Step a d k) : IsPrimitiveRoot (-d) (2*k) := by
  have hm : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  rw [← neg_one_mul d, IsPrimitiveRoot.iff_orderOf,
    (Commute.all ..).orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [← hm.eq_orderOf,← h.prim.eq_orderOf]; exact Nat.coprime_two_left.mpr h.smallOdd),
    ← hm.eq_orderOf,← h.prim.eq_orderOf]

def core (d : ℂ) (k : ℕ) := (arc (-d) k).image (d * ·)
def localSign (d : ℂ) (k : ℕ) (x : ℂ) := decide (x ∈ core d k)

theorem mem_core : x ∈ core d k ↔ ∃ i < k, d*(-d)^i = x := by
  simp only [core,mem_image,mem_arc]
  constructor
  · rintro ⟨y,⟨i,hi,rfl⟩,rfl⟩
    exact ⟨i,hi,rfl⟩
  rintro ⟨i,hi,rfl⟩
  exact ⟨_,⟨_,hi,rfl⟩,rfl⟩

theorem Step.local_one (h : Step a d k) : localSign d k 1 = true := by
  rw [localSign,decide_eq_true_eq,mem_core]
  have hk := h.big
  refine ⟨k-1,by omega,?_⟩
  rw [show d*(-d)^(k-1) = -((-d)^(k-1+1)) by rw [pow_succ]; ring,
    Nat.sub_add_cancel (by omega),half_neg h.generator h.smallOdd.pos,neg_neg]

theorem Step.local_d (h : Step a d k) : localSign d k d = true := by
  rw [localSign,decide_eq_true_eq,mem_core]
  exact ⟨0,h.smallOdd.pos,by simp⟩

theorem Step.core_free (h : Step a d k) : AntipodeFree (core d k) := by
  intro z hz hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,he⟩ := mem_image.mp hn
  rw [← mul_neg] at he
  exact arc_free h.generator h.smallOdd.pos _ hx ((mul_left_cancel₀ h.nz he) ▸ hy)

theorem Step.core_eq (h : Step a d k) : core d k = boundary k (localSign d k) := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro z hz
    have hs : z^k = 1 ∨ z^k = -1 := by
      obtain ⟨i,hi,rfl⟩ := mem_core.mp hz
      apply sq_eq_one_iff.mp
      rw [← pow_mul,mul_comm k,mul_pow,← pow_mul, mul_comm i,pow_mul (-d),
        h.generator.pow_eq_one,one_pow,mul_one,mul_comm 2,pow_mul,h.prim.pow_eq_one,one_pow]
    rcases hs with he|he
    · exact mem_image.mpr ⟨z,(mem_roots h.smallOdd.pos).mpr he,by simp [pick,localSign,hz]⟩
    refine mem_image.mpr ⟨-z,(mem_roots h.smallOdd.pos).mpr ?_,?_⟩
    · rw [h.smallOdd.neg_pow,he,neg_neg]
    simp [pick,localSign,h.core_free _ hz]
  rw [boundary_card h.smallOdd,core,card_image_of_injective _ (mul_right_injective₀ h.nz),
    card_arc h.generator (by omega)]

theorem Step.avoid (h : Step a d k) (hx : x ∈ core d k) (hy : y ∈ core d k) (hne : x ≠ y) :
    x*y ≠ 1 ∧ x*y ≠ d^2 := by
  obtain ⟨i,hi,rfl⟩ := mem_core.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_core.mp hy
  have : i ≠ j := fun e => hne (by rw [e])
  rw [mul_mul_mul_comm,← pow_add,← pow_two,← neg_sq d,← pow_add]
  constructor
  · intro he
    have h' := h.generator.pow_inj (by omega : 2+(i+j) < 2*k)
      (by omega : 0 < 2*k) (he.trans (pow_zero _).symm)
    omega
  intro he
  have h' := h.generator.pow_inj (by omega : 2+(i+j) < 2*k) (by omega : 2 < 2*k) he
  omega

theorem Step.local_absent (h : Step a d k) (hs : s = 1 ∨ s = d^2) :
    Absent k (localSign d k) s := by
  constructor
  · rcases hs with rfl|rfl
    · exact one_mem_roots h.smallOdd.pos
    exact sq_mem h.smallOdd h.inside
  intro x hx y hy hne he hf
  have ha := pick_mem (localSign d k) hx
  have hb := pick_mem (localSign d k) hy
  rw [← h.core_eq] at ha hb
  have ht := h.avoid ha hb (fun e => hne (pick_eq h.smallOdd hx hy e))
  rw [pick_same hf,he] at ht
  exact hs.elim ht.1 ht.2

end EvenRim

end Directions
