/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.WindowBadSite

/-!
# Charging failed pairs to triangle sites

Record the rank offset in the triangle's first exchange and the difference
of the two refined time labels. Clean axes and the matching property recover
the original oriented pair from these two integers and the triangle site.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.SpanCount

open Rank.Projection
variable {P : Finset ℂ} {B L M : ℕ} {e f : ℂ × ℂ} {v : ℤ × ℤ} {d : ℤ}

namespace Bad

theorem identify (hp : Clean P) (he : e ∈ bad P L) (hf : f ∈ bad P L)
    (hi : index P e.1 e.2 = index P f.1 f.2) (hu : endpoint P e v d)
    (hw : endpoint P f v d) : e = f := by
  have hr {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P)
      (hg : rank P v.1 (tag P x) = v.2+d) (hh : rank P v.1 (tag P y) = v.2+d) : x = y :=
    hp.place_inj _ hx hy (rank_injective hp v.1 (hg.trans hh.symm))
  obtain ⟨he,ho,_⟩ := mem_filter.mp he
  obtain ⟨hf,ho',_⟩ := mem_filter.mp hf
  have ha := (index_spec hp he).2
  have hb := (index_spec hp hf).2
  rw [← hi] at hb
  rcases hu with h|h <;> rcases hw with g|g
  · have hx := hr ha.fst hb.fst h g
    rw [← hx] at hb
    exact Prod.ext hx (hp.unique ha hb)
  · have hx := hr ha.fst hb.snd h g
    rw [← hx] at hb
    rw [← hx,← hp.unique ha hb.flip] at ho'
    exact (ho.not_ge ho'.le).elim
  · have hx := hr ha.snd hb.fst h g
    rw [← hx] at hb
    rw [← hx,← hp.unique ha.flip hb] at ho'
    exact (ho.not_ge ho'.le).elim
  have hx := hr ha.snd hb.snd h g
  rw [← hx] at hb
  exact Prod.ext (hp.unique ha.flip hb.flip) hx

theorem interior_bound (hp : Clean P) (hm : slots P * L ≤ M) (hl : 0 < L) :
    ((bad P L).filter (interior P M)).card ≤ 4*M*(triSites P M).card := by
  let E := (bad P L).filter (interior P M)
  have hw (e) (he : e ∈ E) := witness hp hm hl (mem_filter.mp he).1 (mem_filter.mp he).2
  choose! u a hu ha ht hx using hw
  let k (e : ℂ × ℂ) := ((index P e.1 e.2 - (u e).1, a e), u e)
  let I := Ico (-(M:ℤ)) M ×ˢ Ico (0:ℤ) 2
  have hh : Set.MapsTo k ↑E ↑(I ×ˢ triSites P M) :=
    fun e he => mem_product.mpr ⟨mem_product.mpr ⟨ht e he,ha e he⟩,hu e he⟩
  have hj : Set.InjOn k ↑E := by
    intro e he f hf h
    simp only [k,Prod.mk.injEq] at h
    obtain ⟨⟨hi,hd⟩,hv⟩ := h
    rw [← hv] at hi
    have hh := hx f hf
    rw [← hv,← hd] at hh
    exact identify hp (mem_filter.mp he).1 (mem_filter.mp hf).1
      (by omega) (hx e he) hh
  refine (card_le_card_of_injOn _ hh hj).trans_eq ?_
  rw [card_product]
  congr 1
  unfold I
  rw [card_product,Int.card_Ico,Int.card_Ico]
  norm_num
  omega

theorem boundary_bound (hp : Clean P) (M L : ℕ) :
    ((bad P L).filter (fun e => ¬ interior P M e)).card ≤ 2*M*P.card := by
  let E := (bad P L).filter (fun e => ¬ interior P M e)
  let A := Ico (0:ℤ) (M:ℤ)
  let C := Ico ((count P:ℤ)-M) (count P:ℤ)
  have hs : E ⊆ Rank.Projection.pairs P := (filter_subset ..).trans (filter_subset ..)
  have hh : Set.MapsTo (locate P) ↑E ↑((A ∪ C) ×ˢ sites P) := by
    intro e he
    have hv := mem_product.mp (mem_filter.mp (locate_mem hp (hs he))).1
    refine mem_product.mpr ⟨?_,hv.2⟩
    have hi : index P e.1 e.2 ∈ labels P := hv.1
    have hn := (mem_filter.mp he).2
    change index P e.1 e.2 ∈ A ∪ C
    simp only [mem_labels,valid] at hi
    simp only [mem_union,A,C,mem_Ico]
    unfold interior at hn
    omega
  apply (card_le_card_of_injOn _ hh ((locate_inj hp).mono (coe_subset.mpr hs))).trans
  rw [card_product,sites_card]
  apply Nat.mul_le_mul_right
  apply (card_union_le ..).trans
  simp only [A,C,Int.card_Ico]
  omega

end Bad

theorem bad_bound (hp : Clean P) (hb : LineBound P B) (hl : 0 < L) :
    (bad P L).card ≤ 2*((2*B+1)*L)*P.card +
      4*((2*B+1)*L)*(triSites P ((2*B+1)*L)).card := by
  let M := (2*B+1)*L
  rw [← card_filter_add_card_filter_not (Bad.interior P M),add_comm]
  apply Nat.add_le_add (Bad.boundary_bound hp M L)
  exact Bad.interior_bound hp (Nat.mul_le_mul_right _ (slots_le hb)) hl

end Directions.BandGap.Lift.SpanCount
