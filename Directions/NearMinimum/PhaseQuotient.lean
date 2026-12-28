module

public import Directions.NearMinimum.PhaseHoles

/-!
# Removing the full rotation group

The h-th power map sends a marked transversal with h missing products
onto a marked pattern with a single missing product. Lifting is the
inverse operation.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

variable {q h : ℕ} {S T : Finset ℂ} {p x : ℂ}

theorem lift_product (hh : 0 < h) (hu : UnitSet S) : lift h (S*S) = lift h S * lift h S := by
  ext z
  rw [mem_lift hh]
  constructor
  · intro hz
    obtain ⟨u,hu',v,hv,he⟩ := mem_mul.mp hz
    have hn := unit_ne (hu _ hu')
    obtain ⟨x,hx⟩ := root_exists hh hn
    have hx0 : x ≠ 0 := fun e => hn (by rw [← hx,e,zero_pow hh.ne'])
    refine mem_mul.mpr ⟨x,(mem_lift hh).mpr (by rwa [hx]),z/x,(mem_lift hh).mpr ?_,
      mul_div_cancel₀ _ hx0⟩
    rwa [div_pow,← he,hx,mul_div_cancel_left₀ _ hn]
  intro hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  rw [mul_pow]
  exact mul_mem_mul ((mem_lift hh).mp hx) ((mem_lift hh).mp hy)

theorem lift_injective (hh : 0 < h) (hu : UnitSet S) (hv : UnitSet T)
    (he : lift h S = lift h T) : S = T := by
  have hsub (A B : Finset ℂ) (ha : UnitSet A) (he : lift h A = lift h B) : A ⊆ B := by
    intro x hx
    obtain ⟨z,rfl⟩ := root_exists hh (unit_ne (ha _ hx))
    rw [← mem_lift hh,← he,mem_lift hh]; exact hx
  exact Subset.antisymm (hsub _ _ hu he) (hsub _ _ hv he.symm)

theorem HalfSet.lift (hs : HalfSet S q) (ho : Odd h) : HalfSet (Phase.lift h S) (q*h) := by
  have hq := hs.pos
  have hp := ho.pos
  have hq' : 2 ≤ q*h := by nlinarith
  refine ⟨hs.even.mul_right _,hq',?_,by rw [card_lift hp hs.units,hs.size],?_⟩
  · intro z hz
    rw [mem_roots (by omega : 0 < 2*(q*h)),← mul_assoc,mul_comm _ h,pow_mul]
    exact (mem_roots hs.twice).mp (hs.sub ((mem_lift hp).mp hz))
  intro z hz hn
  rw [mem_lift hp,ho.neg_pow] at hn
  exact hs.free _ ((mem_lift hp).mp hz) hn

theorem HalfSet.holes_lift (hs : HalfSet S q) (ho : Odd h) :
    holes (Phase.lift h S) (q*h) = Phase.lift h (holes S q) := by
  ext z
  rw [holes,← lift_product ho.pos hs.units,mem_sdiff,mem_lift ho.pos,mem_lift ho.pos,
    holes,mem_sdiff,mem_roots (hs.lift ho).twice,mem_roots hs.twice,← mul_assoc,
    mul_comm _ h,pow_mul]

theorem HalfSet.holes_size (hs : HalfSet S q) (ho : Odd h) :
    (holes (Phase.lift h S) (q*h)).card = (holes S q).card * h := by
  rw [hs.holes_lift ho,card_lift ho.pos]
  exact fun _ hx => roots_unit hs.twice (mem_sdiff.mp hx).1

theorem Marked.raised (hs : Marked S q (p^h)) (ho : Odd h) :
    Marked (lift h S) (q*h) p := by
  refine ⟨hs.toHalfSet.lift ho,?_,?_⟩
  · rw [mem_lift ho.pos,one_pow]
    exact hs.base
  rw [hs.toHalfSet.holes_lift ho,mem_lift ho.pos]
  exact hs.gap

theorem Marked.descend (hs : Marked S (q*h) p) (ho : Odd h)
    (hc : h ∣ (holes S (q*h)).card) :
    ∃ T, Marked T q (p^h) ∧ S = lift h T := by
  let T := S.image (·^h)
  have hp := ho.pos
  have hq : 2 ≤ q := by
    have he := hs.even
    have ht : Even q := (Nat.even_mul.mp he).resolve_right (Nat.not_even_iff_odd.mpr ho)
    have hq := hs.pos
    rw [Nat.even_iff] at ht
    by_contra! h
    have : q = 0 := by omega
    simp [this] at hq
  have hq0 : 0 < 2*q := by omega
  have hu : T ⊆ roots (2*q) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [mem_roots hq0,← pow_mul,mul_comm h,mul_assoc]
    exact (mem_roots hs.twice).mp (hs.sub hx)
  have he : S = lift h T := by
    ext z
    rw [mem_lift hp]
    refine ⟨fun hz => mem_image_of_mem _ hz,?_⟩
    intro ht
    obtain ⟨x,hx,he⟩ := mem_image.mp ht
    have h0 := unit_ne (hs.units _ hx)
    have hr : z/x ∈ Phase.periods S (q*h) := by
      have h1 : (z/x)^h = 1 := by rw [div_pow,← he,div_self (pow_ne_zero h h0)]
      rw [hs.periods rfl,mem_roots (card_pos.mpr ⟨_,hs.gap⟩)]
      obtain ⟨m,hm⟩ := hc
      rw [hm,pow_mul,h1,one_pow]
    simpa [div_mul_cancel₀ _ h0] using (mem_filter.mp hr).2 _ hx
  have hT : HalfSet T q := by
    refine ⟨(Nat.even_mul.mp hs.even).resolve_right (Nat.not_even_iff_odd.mpr ho),hq,hu,?_,?_⟩
    · apply Nat.eq_of_mul_eq_mul_right hp
      rw [← card_lift hp (show UnitSet T from fun _ hx => roots_unit hq0 (hu hx)),← he,hs.size]
    intro x hx hn
    obtain ⟨y,rfl⟩ := root_exists hp (unit_ne (roots_unit hq0 (hu hx)))
    have hy : y ∈ S := by rw [he,mem_lift hp];exact hx
    exact hs.free _ hy (by rw [he,mem_lift hp,ho.neg_pow];exact hn)
  have hm := hs.gap
  rw [he,hT.holes_lift ho,mem_lift hp] at hm
  exact ⟨T,⟨hT,mem_image.mpr ⟨1,hs.base,one_pow h⟩,hm⟩,he⟩

theorem Marked.down (hs : Marked S (q*h) p) (ho : Odd h)
    (hc : (holes S (q*h)).card = h) :
    ∃ T, Marked T q (p^h) ∧ Pattern T q ∧ S = lift h T := by
  obtain ⟨T,hT,he⟩ := hs.descend ho (dvd_of_eq hc.symm)
  refine ⟨T,hT,hT.pattern ?_,he⟩
  rw [he,hT.toHalfSet.holes_size ho] at hc
  exact Nat.eq_of_mul_eq_mul_right ho.pos (hc.trans (one_mul _).symm)

end Phase

end Directions
