module

public import Directions.NearMinimum.PhaseQuotient
public import Directions.Occupancy.Winding

/-!
# All transversals with a prescribed missing product

The reflection x ↦ −p/x interchanges the two classes of the q-th
power map. On the class H_q choose one of each antipodal pair and
keep 1. Reflection fills in the other class.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

open Complex

variable {q : ℕ} {R D S : Finset ℂ} {x y p : ℂ}

structure Representatives (R : Finset ℂ) (q : ℕ) : Prop where
  even : Even q
  pos : 2 ≤ q
  sub : R ⊆ roots q
  size : 2*R.card = q
  free : AntipodeFree R
  base : 1 ∈ R

theorem reps_exist (he : Even q) (hq : 2 ≤ q) : ∃ R, Representatives R q := by
  obtain ⟨k,hk⟩ := he
  rw [← two_mul] at hk
  subst q
  have hp : 0 < k := by omega
  have hg := isPrimitiveRoot_exp (2*k) (by omega)
  let g := exp (2*Real.pi*I/(2*k : ℕ))
  have hg' : IsPrimitiveRoot g (2*k) := hg
  refine ⟨arc g k,⟨even_two_mul _,hq,?_,by rw [card_arc hg' (by omega)],arc_free hg' hp,
    mem_arc.mpr ⟨0,hp,pow_zero _⟩⟩⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_arc.mp hx
  rw [mem_roots (by omega : 0 < 2*k),← pow_mul,mul_comm i,pow_mul,hg'.pow_eq_one,one_pow]

def switched (R D : Finset ℂ) := R \ D ∪ D.image (-·)

theorem Representatives.switch (h : Representatives R q) (hd : D ⊆ R.erase 1) :
    Representatives (switched R D) q := by
  have hs : D ⊆ R := hd.trans (erase_subset ..)
  have hp : 0 < q := by have := h.pos;omega
  have hj : Disjoint (R \ D) (D.image (-·)) := by
    refine disjoint_left.mpr fun _ ht hu => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact h.free _ (hs hx) (mem_sdiff.mp ht).1
  refine ⟨h.even,h.pos,union_subset (sdiff_subset.trans h.sub) (image_subset_iff.mpr ?_),
    ?_,?_,mem_union_left _ (mem_sdiff.mpr ⟨h.base,fun he => (mem_erase.mp (hd he)).1 rfl⟩)⟩
  · intro x hx
    rw [mem_roots hp,h.even.neg_pow]
    exact (mem_roots hp).mp (h.sub (hs hx))
  · rw [switched,card_union_of_disjoint hj,card_image_of_injective _ neg_injective,
      card_sdiff_add_card_eq_card hs,h.size]
  intro x hx hn
  rcases mem_union.mp hx with ht|ht
  · obtain ⟨ht,hd⟩ := mem_sdiff.mp ht
    rcases mem_union.mp hn with hh|hh
    · exact h.free _ ht (mem_sdiff.mp hh).1
    obtain ⟨y,hy,he⟩ := mem_image.mp hh
    exact hd (neg_inj.mp he ▸ hy)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  rw [neg_neg] at hn
  rcases mem_union.mp hn with hh|hh
  · exact (mem_sdiff.mp hh).2 hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
  exact h.free _ (hs hz) (hs hy)

def mate (p x : ℂ) := -(p/x)
def doubled (p : ℂ) (R : Finset ℂ) := R ∪ R.image (mate p)

theorem gap_nonzero (hq : 2 ≤ q) (hp : p^q = -1) : p ≠ 0 := by
  rintro rfl
  simp [zero_pow (by omega : q ≠ 0)] at hp

theorem mate_mate (hn : p ≠ 0) (x : ℂ) : mate p (mate p x) = x := by
  rw [mate,mate,div_neg,neg_neg,div_div_cancel₀ hn]

theorem Representatives.mate_pow (h : Representatives R q) (hp : p^q = -1) (hx : x ∈ R) :
    (mate p x)^q = -1 := by
  have hq := h.pos
  rw [mate,h.even.neg_pow,div_pow,hp,(mem_roots (by omega : 0 < q)).mp (h.sub hx),div_one]

theorem Representatives.mark (h : Representatives R q) (hp : p^q = -1) :
    Marked (doubled p R) q p := by
  have hq := h.pos
  have hz : 0 < q := by omega
  have hn := gap_nonzero hq hp
  have he (x : ℂ) (hx : x ∈ R) : x^q = 1 := (mem_roots hz).mp (h.sub hx)
  have hu : R.image (mate p) ⊆ roots (2*q) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    rw [mem_roots (by omega),mul_comm 2,pow_mul,h.mate_pow hp hx]
    norm_num
  have hj : Disjoint R (R.image (mate p)) := by
    refine disjoint_left.mpr fun _ ht hv => ?_
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    have := he _ ht
    rw [h.mate_pow hp hx] at this
    norm_num at this
  have hfree : AntipodeFree (doubled p R) := by
    intro x hx ht
    rcases mem_union.mp hx with hr|hr
    · rcases mem_union.mp ht with hs|hs
      · exact h.free _ hr hs
      obtain ⟨y,hy,hv⟩ := mem_image.mp hs
      have hh := h.mate_pow hp hy
      rw [hv,h.even.neg_pow,he _ hr] at hh
      norm_num at hh
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
    rcases mem_union.mp ht with hs|hs
    · have hh := he _ hs
      rw [h.even.neg_pow,h.mate_pow hp hy] at hh
      norm_num at hh
    obtain ⟨z,hz',heq⟩ := mem_image.mp hs
    have hev : z = -y := by
      rw [← mate_mate hn z,heq]
      simp [mate,div_div_cancel₀ hn]
    exact h.free _ hy (hev ▸ hz')
  have hsub : doubled p R ⊆ roots (2*q) := by
    refine union_subset ?_ hu
    intro x hx
    rw [mem_roots (by omega),mul_comm 2,pow_mul,he _ hx,one_pow]
  refine ⟨⟨h.even,h.pos,hsub,?_,hfree⟩,mem_union_left _ h.base,mem_sdiff.mpr ⟨?_,?_⟩⟩
  · have hi : Function.Injective (mate p) := Function.LeftInverse.injective (mate_mate hn)
    rw [doubled,card_union_of_disjoint hj,card_image_of_injective _ hi,← two_mul,h.size]
  · rw [mem_roots (by omega),mul_comm 2,pow_mul,hp]
    norm_num
  intro hh
  obtain ⟨x,hx,y,hy,heq⟩ := mem_mul.mp hh
  have hx0 := unit_ne (roots_unit (by omega : 0 < 2*q) (hsub hx))
  have hm : mate p x ∈ doubled p R := by
    rcases mem_union.mp hx with hs|hs
    · exact mem_union_right _ (mem_image_of_mem _ hs)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    rw [mate_mate hn]
    exact mem_union_left _ hu
  rw [mate,← heq,mul_div_cancel_left₀ _ hx0,heq] at hm
  exact hfree _ hy hm

open scoped Classical in
def markedSets (q : ℕ) (p : ℂ) := (roots (2*q)).powerset.filter fun S => Marked S q p

theorem mem_markedSets : S ∈ markedSets q p ↔ Marked S q p := by
  classical
  exact ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨mem_powerset.mpr h.sub,h⟩⟩

theorem Representatives.decode (h : Representatives R q) (hp : p^q = -1)
    (hd : D ⊆ R.erase 1) (hx : x ∈ R) :
    x ∈ doubled p (switched R D) ↔ x ∉ D := by
  constructor
  · intro ht hv
    exact ((h.switch hd).mark hp).free _ ht
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hv)))
  exact fun hn => mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hx,hn⟩))

theorem Representatives.encode (h : Representatives R q) (hs : Marked S q p) :
    ∃ D ⊆ R.erase 1, doubled p (switched R D) = S := by
  let D := R \ S
  have hd : D ⊆ R.erase 1 := fun z hz => mem_erase.mpr
    ⟨fun e => (mem_sdiff.mp hz).2 (by rw [e];exact hs.base),(mem_sdiff.mp hz).1⟩
  have ht : switched R D ⊆ S := by
    intro z hz
    rcases mem_union.mp hz with hv|hv
    · obtain ⟨hz,hn⟩ := mem_sdiff.mp hv
      exact by_contra fun he => hn (mem_sdiff.mpr ⟨hz,he⟩)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    have hq := h.pos
    have hr : x ∈ roots (2*q) := by
      rw [mem_roots hs.twice,mul_comm 2,pow_mul,
        (mem_roots (by omega : 0 < q)).mp (h.sub (mem_sdiff.mp hx).1),one_pow]
    exact (hs.choice hr).resolve_left (mem_sdiff.mp hx).2
  have hv := (h.switch hd).mark (hs.negative hs.gap)
  exact ⟨D,hd,eq_of_subset_of_card_le (union_subset ht
    (image_subset_iff.mpr fun _ hx => hs.reflect hs.gap (ht hx))) (by rw [hs.size,hv.size])⟩

theorem marked_count (he : Even q) (hq : 2 ≤ q) (hp : p^q = -1) :
    (markedSets q p).card = 2^(q/2-1) := by
  obtain ⟨R,hr⟩ := reps_exist he hq
  have hh : (R.erase 1).powerset.card = 2^(q/2-1) := by
    rw [card_powerset,card_erase_of_mem hr.base,← hr.size,Nat.mul_div_cancel_left _ (by decide)]
  rw [← hh]
  symm
  refine card_bij (fun D _ => doubled p (switched R D)) ?_ ?_ ?_
  · exact fun _ hd => mem_markedSets.mpr ((hr.switch (mem_powerset.mp hd)).mark hp)
  · intro D hd E he hv
    have hs := mem_powerset.mp hd
    have ht := mem_powerset.mp he
    ext x
    by_cases hx : x ∈ R
    · rw [← not_iff_not,← hr.decode hp hs hx,← hr.decode hp ht hx,hv]
    exact iff_of_false (fun h => hx (mem_erase.mp (hs h)).2)
      (fun h => hx (mem_erase.mp (ht h)).2)
  intro S hs
  obtain ⟨D,hd,hv⟩ := hr.encode (mem_markedSets.mp hs)
  exact ⟨D,mem_powerset.mpr hd,hv⟩

end Phase

end Directions
