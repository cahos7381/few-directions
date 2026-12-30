/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpLoss

/-!
# The exceptional fans and the old polygonal layer
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound Trim Chord
variable {P C I A : Finset ℂ} {k h e : ℕ}

theorem union_cost (hh : 0 < h) (he : Even h) (ha : C ⊆ roots h)
    (hp : ∀ p ∈ I, p ≠ 0 ∧ ‖p‖ ≠ 1) (hi : Set.InjOn symmetry ↑I) :
    (∑ p ∈ I, (outside h C p).card) + crossCost h * I.card ≤
      (I.biUnion (outside h C)).card + crossCost h * I.card^2 := by
  let F := outside h C
  induction I using Finset.induction_on with
  | empty => simp
  | @insert p I hpi ih =>
    have hs := subset_insert p I
    have h₀ := ih (fun _ h => hp _ (hs h)) (hi.mono (coe_subset.mpr hs))
    have hm := mem_insert_self p I
    obtain ⟨hp',ho⟩ := hp p hm
    have hl : (F p ∩ I.biUnion F).card ≤ I.card*(2*crossCost h) := by
      have hsub : F p ∩ I.biUnion F ⊆ I.biUnion (fun q => F p ∩ F q) := by
        intro d hd
        obtain ⟨hm,hd⟩ := mem_inter.mp hd
        obtain ⟨q,hq,hd⟩ := mem_biUnion.mp hd
        exact mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨hm,hd⟩⟩
      apply (card_le_card hsub).trans
      apply card_biUnion_le_card_mul
      intro q hq
      obtain ⟨hq₀,hq'⟩ := hp q (hs hq)
      exact outside_intersection hh he ha hp' ho hq₀ hq'
        (fun e => hpi ((hi hm (hs hq) e).symm ▸ hq))
    have hx := card_union_add_card_inter (F p) (I.biUnion F)
    rw [sum_insert hpi,card_insert_of_notMem hpi,biUnion_insert]
    unfold F at *
    linarith only [h₀,hx,hl]

namespace Normal

theorem coverage (g : Normal P A (k+1) h e) (i : Poles P A I (k+1)) :
    h + (∑ p ∈ I, (outside h (both A) p).card) + crossCost h*k ≤
      (lines P).card + crossCost h*k^2 := by
  have hh := g.layer.pos
  have hu := g.layer.even
  have hs := Trim.double hh hu g.layer.layer.sub
  have hc := union_cost hh hu hs (fun _ hp => (i.data g.layer hp).2) i.inj
  have hA := i.count
  rw [Nat.add_sub_cancel] at hA
  rw [hA] at hc
  let T := I.biUnion (outside h (both A))
  have he : Disjoint (codes A) T := by
    rw [g.layer.layer.dirs]
    apply disjoint_left.mpr
    intro d hd ht
    obtain ⟨p,_,hf⟩ := mem_biUnion.mp ht
    exact (mem_sdiff.mp hf).2 hd
  have ht : T ⊆ codes P := by
    intro d hd
    obtain ⟨p,hp,hf⟩ := mem_biUnion.mp hd
    have hn := (mem_sdiff.mp (g.extreme.symm _ (mem_erase.mp (i.sub hp)).2)).1
    have hy := i.seen g.layer hp
    rw [targets,ite_eq_left hn] at hy
    exact hy (mem_sdiff.mp hf).1
  have hb := card_le_card (union_subset (codes_mono g.layer.main.sub) ht)
  rw [card_union_of_disjoint he,g.layer.layer.card hh,←card_lines] at hb
  unfold T at hb
  omega

theorem cap_sum (g : Normal P A (k+1) h e) (hb : LineBound (insert 0 P) 3)
    (i : Poles P A I (k+1)) :
    k*(both A).card ≤ (∑ p ∈ I, (outside h (both A) p).card) + 12*k := by
  have h := sum_le_sum (s:=I) (fun _ hp => g.extreme.cap_ray hb (i.sub hp))
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,i.count,Nat.add_sub_cancel,
    mul_comm k 12] at h
  exact h

theorem gp_sum (g : Normal P A (k+1) h e) (hg : General P) (hk : 2 ≤ k)
    (i : Poles P A I (k+1)) :
    k*(both A).card + 12 ≤ (∑ p ∈ I, (outside h (both A) p).card) + 12*k +
      (roots h \ A).card + imbalance A := by
  have hI := i.count
  rw [Nat.add_sub_cancel] at hI
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp (show 1 < I.card by omega)
  let F (p : ℂ) := (outside h (both A) p).card
  let J := (I.erase p).erase q
  have hs : J ⊆ I := (erase_subset ..).trans (erase_subset ..)
  have hq' := mem_erase.mpr ⟨hne.symm,hq⟩
  have hc : J.card+2 = k := by
    unfold J
    have := card_erase_add_one hq'
    have := card_erase_add_one hp
    omega
  have ha := sum_le_sum (s:=J) (fun _ hp =>
    g.extreme.cap_ray ((LineBound.of_general hg).insert_point 0) (i.sub (hs hp)))
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul] at ha
  have he : (∑ x ∈ J, F x) + F q + F p = ∑ x ∈ I, F x := by
    unfold J
    rw [sum_erase_add _ _ hq',sum_erase_add _ _ hp]
  have h₁ := g.extreme.gp_ray hg (i.sub hp)
  have h₂ := g.extreme.gp_ray hg (i.sub hq)
  unfold F at he
  linarith only [ha,he,h₁,h₂,hc,congrArg (· * (both A).card) hc]

theorem parity (g : Normal P A (k+1) h e) :
    A.card%2 ≤ imbalance A ∧ A.card%2 ≤ (roots h \ A).card := by
  have hz : 0 ∉ both A := fun hx => unit_ne (g.extreme.units _ hx) rfl
  have h : Even (both A).card := by
    by_contra hn
    obtain ⟨x,hx,hn⟩ := odd_asymmetric (Nat.not_even_iff_odd.mp hn) hz
    exact hn (both_symm _ _ hx)
  have he := g.extreme.even
  rw [Nat.even_iff] at h he
  have hs := card_le_card (show A ⊆ both A from subset_union_left)
  have ht := card_sdiff_add_card_eq_card g.extreme.layer.sub
  rw [card_roots g.extreme.pos] at ht
  unfold imbalance
  omega

end Normal
end Directions.BandGap.Lift.CapSharp
