/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Inactive.CGRankPacking

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Finite unions of boxes and the cost of a bounded enlargement. -/

namespace ComplexGap

namespace Rank

variable {S : Finset Chart} {G : Type*} [AddCommGroup G] {D E R : Finset G}
  {n m k d b : ℕ} {x : ℂ}

def shellFactor (d b : ℕ) := d * (2*(1+b))^(d-1) * (2*(b+1))

theorem shell_count (hn : 0<n) (b d : ℕ) :
    (2*(n+b))^d - (2*(n-1))^d ≤ shellFactor d b * n^(d-1) := by
  let x := 2*(n+b)
  let y := 2*(n-1)
  have hy : y≤x := by unfold x y;omega
  have hx : x ≤ (2*(1+b))*n := by unfold x;nlinarith
  have ht (i : ℕ) (hi : i∈range d) : x^i * y^(d-1-i) ≤ x^(d-1) := by
    have hu := mem_range.mp hi
    apply (Nat.mul_le_mul_left (x^i) (Nat.pow_le_pow_left hy (d-1-i))).trans
    rw [←pow_add,show i+(d-1-i)=d-1 by omega]
  have hs := sum_le_sum ht
  rw [sum_const,card_range,smul_eq_mul] at hs
  change x^d - y^d ≤ _
  rw [←geom_sum₂_mul_of_ge hy]
  calc
    _ ≤ d*x^(d-1)*(x-y) := Nat.mul_le_mul_right _ hs
    _ ≤ d*((2*(1+b))*n)^(d-1)*(2*(b+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)) (by unfold x y;omega)
    _ = _ := by unfold shellFactor;rw [mul_pow];ring

namespace Model

variable (M : Model S D)

def region (R E : Finset G) (n : ℕ) :=
  ((M.labels ×ˢ R) ×ˢ cube E n).image fun p => M.draw p.1.1 (p.1.2+value E p.2)

theorem region_mem : x ∈ M.region R E n ↔
    ∃ u∈M.labels, ∃ r∈R, ∃ a∈cube E n, M.draw u (r+value E a) = x := by
  constructor
  · intro hx
    obtain ⟨⟨⟨u,r⟩,a⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨h,ha⟩ := mem_product.mp hp
    obtain ⟨hu,hr⟩ := mem_product.mp h
    exact ⟨u,hu,r,hr,a,ha,rfl⟩
  rintro ⟨u,hu,r,hr,a,ha,rfl⟩
  exact mem_image.mpr ⟨((u,r),a),mem_product.mpr ⟨mem_product.mpr ⟨hu,hr⟩,ha⟩,rfl⟩

theorem region_lower (hr : 0∈R) (h : Frame D E) (n : ℕ) :
    (2*n)^E.card ≤ (M.region R E n).card := by
  obtain ⟨u,hu,hf⟩ := M.chart
  rw [←cube_count]
  apply card_le_card_of_injOn (fun a => M.draw u (value E a))
  · intro a ha
    exact M.region_mem.mpr ⟨u,hu,0,hr,a,ha,by rw [zero_add]⟩
  exact (hf.comp h.free.injective).injOn

theorem region_empty (R : Finset G) (hd : 0<E.card) : M.region R E 0 = ∅ := by
  have hc : cube E 0 = ∅ := card_eq_zero.mp (by rw [cube_count,mul_zero,zero_pow hd.ne'])
  simp [region,hc]

theorem region_boundary (R E : Finset G) (hn : 0<n) (b : ℕ) :
    (M.region R E (n+b) \ M.region R E (n-1)).card ≤
      (M.labels.card*R.card*shellFactor E.card b)*n^(E.card-1) := by
  let W := (M.labels ×ˢ R) ×ˢ (cube E (n+b) \ cube E (n-1))
  let f (p : (ℂ × G) × (E → ℤ)) := M.draw p.1.1 (p.1.2+value E p.2)
  have hs : M.region R E (n+b) \ M.region R E (n-1) ⊆ W.image f := by
    intro z hz
    obtain ⟨hz,hm⟩ := mem_sdiff.mp hz
    obtain ⟨u,hu,r,hr,a,ha,rfl⟩ := M.region_mem.mp hz
    have hx : a∉cube E (n-1) :=
      fun h => hm (M.region_mem.mpr ⟨u,hu,r,hr,a,h,rfl⟩)
    exact mem_image.mpr ⟨((u,r),a),mem_product.mpr
      ⟨mem_product.mpr ⟨hu,hr⟩,mem_sdiff.mpr ⟨ha,hx⟩⟩,rfl⟩
  apply ((card_le_card hs).trans card_image_le).trans
  unfold W
  rw [card_product,card_product,card_sdiff_of_subset (cube_mono E (by omega)),
    cube_count,cube_count,mul_assoc (M.labels.card*R.card)]
  exact Nat.mul_le_mul_left _ (shell_count hn _ _)

theorem region_cover (h : ∀ r∈R, ∀ x∈D,
    ∃ s∈R, ∃ a∈cube E b, r+x=s+value E a)
    {z : Chart} (hz : z∈S) (hx : x ∈ M.region R E n) :
    act z x ∈ M.region R E (n+b) := by
  obtain ⟨u,hu,r,hr,a,ha,rfl⟩ := M.region_mem.mp hx
  obtain ⟨v,hv,t,ht,hf⟩ := M.cover z hz u hu
  obtain ⟨s,hs,c,hc,he⟩ := h r hr t ht
  refine M.region_mem.mpr ⟨v,hv,s,hs,_,cube_add ha hc,?_⟩
  rw [hf,add_right_comm r,he,value_add,add_assoc s,add_comm (value E c)]

end Model

end Rank

end ComplexGap

end Directions.Critical
