module

public import Addenda.Asymptotics.BadWeight

/-!
# Three noncancelling labels of total weight four
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

namespace Packet
variable (g : Packet X p r W)
include g

theorem doubled (ha : a ∈ marks X) (hb : b ∈ marks X) (hc : c ∈ marks X) :
    val p r a + val p r a + val p r b + val p r c ≠ 0 := by
  intro he
  rcases four (g.norm _ ha) (g.norm _ ha) (g.norm _ hb) (g.norm _ hc) he with h|h|h
  · exact g.pair _ ha _ ha h
  · exact g.pair _ ha _ hb h
  exact g.pair _ ha _ hc h

theorem half (hs : S ⊆ marks X) (hc : S.card=3) (hw : ∑ i ∈ S, W i.1 = 4) :
    ∑ i ∈ S, bill p r W i ≠ 0 := by
  obtain ⟨i,j,k,h₁,h₂,h₃,rfl⟩ := card_eq_three.mp hc
  have hi := hs (show i ∈ ({i,j,k} : Finset Mark) by simp)
  have hj := hs (show j ∈ ({i,j,k} : Finset Mark) by simp)
  have hk := hs (show k ∈ ({i,j,k} : Finset Mark) by simp)
  have hp := g.positive _ hi
  have hq := g.positive _ hj
  have hr := g.positive _ hk
  intro he
  simp [h₁,h₂,h₃,bill] at he hw
  have ht : (W i.1=2 ∧ W j.1=1 ∧ W k.1=1) ∨
      (W i.1=1 ∧ W j.1=2 ∧ W k.1=1) ∨ (W i.1=1 ∧ W j.1=1 ∧ W k.1=2) := by omega
  rcases ht with ⟨hx,hy,hz⟩|⟨hx,hy,hz⟩|⟨hx,hy,hz⟩ <;> norm_num [hx,hy,hz] at he
  · exact g.doubled hi hj hk (by linear_combination he)
  · exact g.doubled hj hi hk (by linear_combination he)
  exact g.doubled hk hi hj (by linear_combination he)

theorem three (hs : S ⊆ marks X) (hc : S.card = 3) :
    ∑ i ∈ S, bill p r W i ≠ 0 := by
  intro he
  have hr := g.flipped hs he
  have ht : S.image rev ⊆ marks X := image_subset_iff.mpr fun i hi => rev_mem (hs hi)
  by_cases h : Disjoint S (S.image rev)
  · have hu := union_subset hs ht
    have hv := g.size
    have hz := eq_of_subset_of_card_le hu (by
      rw [mark_size,card_union_of_disjoint h,card_image_of_injective _ rev_inj,hc]
      omega)
    have hw := g.weight
    rw [←hz,sum_union h,sum_image rev_inj.injOn] at hw
    exact g.half hs hc (by simp only [rev] at hw;omega) he
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp h
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hj
  have hsub : ({rev j,j} : Finset Mark) ⊆ S := insert_subset hi (singleton_subset_iff.mpr hj')
  have hh : (S \ {rev j,j}).card = 1 := by rw [card_sdiff_of_subset hsub,card_pair (rev_ne _),hc]
  obtain ⟨f,hf⟩ := card_eq_one.mp hh
  have hm := hs (sdiff_subset (show f ∈ S \ {rev j,j} by rw [hf];simp))
  have hl := sum_sdiff (f := bill p r W) hsub
  rw [hf,sum_singleton,he,sum_insert (by simpa using rev_ne j),sum_singleton] at hl
  have hl' := sum_sdiff (f := fun i => bill p r W (rev i)) hsub
  rw [sum_image rev_inj.injOn] at hr
  rw [hf,sum_singleton,hr,sum_insert (by simpa using rev_ne j),sum_singleton,rev_rev] at hl'
  have hd : bill p r W f = bill p r W (rev f) := by linear_combination hl - hl'
  exact g.diff _ hm (mul_left_cancel₀ (show (W f.1 : ℂ) ≠ 0 by exact_mod_cast (g.positive _ hm).ne') hd)

end Packet


theorem Packet.minimal (g : Packet X p r W) (hs : S ⊆ marks X) (hp : 0 < S.card)
    (ht : S.card < (marks X).card) : ∑ i ∈ S, bill p r W i ≠ 0 := by
  have hz := g.size
  have hn : (marks X).card ≤ 6 := by rw [mark_size];omega
  by_cases h : S.card ≤ 2
  · exact g.short hs hp h
  by_cases h' : S.card = 3
  · exact g.three hs h'
  intro he
  have hv := sum_sdiff (f := bill p r W) hs
  rw [he,g.full,add_zero] at hv
  have hc := card_sdiff_of_subset hs
  exact g.short sdiff_subset (by omega) (by omega) hv

end Tangencies

end Trace

end Directions
