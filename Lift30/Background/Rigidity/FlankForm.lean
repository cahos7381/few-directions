module

public import Lift30.Background.Rigidity.FlankWrap

/-!
# All subsets containing a run with just two other vertices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Flank

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
theorem two_form (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hs : S⊆roots N) (ha : arc g t⊆S) (hc : S.card=t+2) :
    ∃ b c, t≤b ∧ b<c ∧ c<N ∧ S=vertices g t b c := by
  let _ : NeZero N := ⟨hp.ne'⟩
  have htN := card_le_card hs
  rw [card_roots hp] at htN
  have he : (S \ arc g t).card=2 := by
    rw [card_sdiff_of_subset ha,size_arc hg (by omega),hc]
    omega
  have hb (z) (hz : z∈S \ arc g t) : ∃ i, t≤ i ∧ i<N ∧ g^i=z := by
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hz
    obtain ⟨i,hi,h⟩ := hg.eq_pow_of_pow_eq_one ((mem_roots hp).mp (hs hu))
    exact ⟨i,le_of_not_gt fun h' => hv (mem_arc.mpr ⟨i,h',h⟩),hi,h⟩
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp he
  obtain ⟨b,hb₁,hb₂,rfl⟩ := hb x (by simp [he])
  obtain ⟨c,hc₁,hc₂,rfl⟩ := hb y (by simp [he])
  have hv := sdiff_union_of_subset ha
  rw [he] at hv
  have hs' : S=insert (g^b) (insert (g^c) (arc g t)) := by
    simpa using hv.symm
  rcases lt_or_gt_of_ne (ne_of_apply_ne (g^·) hxy) with h|h
  · exact ⟨b,c,hb₁,h,hc₂,by rw [hs',vertices,shape,image_insert,image_insert,insert_comm];rfl⟩
  exact ⟨c,b,hc₁,h,hb₂,by rw [hs',vertices,shape,image_insert,image_insert];rfl⟩

theorem layout_valid (ht : 3≤t) (f : Layout N t b c) (hg : IsPrimitiveRoot g N) :
    vertices g t b c⊆roots N ∧ arc g t⊆vertices g t b c ∧
    (vertices g t b c).card=t+2 ∧ (lines (vertices g t b c)).card=4*t-2 := by
  have hb : t≤b := by unfold Layout at f;omega
  have hc : b<c := by unfold Layout at f;omega
  have hn : c<N := by unfold Layout at f;omega
  obtain ⟨hv,hs,-⟩ := bounded (by omega) hg (inside hc hn hb)
  exact ⟨hs,image_mono _ ((subset_insert ..).trans (subset_insert ..)),
    hv.trans (size hb hc),(layout_iff ht hb hc hn hg).mpr f⟩

end Turn.Flank

end Directions
