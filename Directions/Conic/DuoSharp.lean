module

public import Directions.Conic.DuoPalette

/-!
# Balanced examples with disjoint colour classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open Filter Topology Third LinearBound

variable {P Q A B T S : Finset ℂ} {h k n D : ℕ} {r : ℝ}

def rim (A B : Finset ℂ) := A ∪ B.image (-·)

theorem rim_size (hh : 0 < h) (ho : Odd h) (ha : A ⊆ roots h) (hb : B ⊆ roots h) :
    (rim A B).card = A.card+B.card := by
  have hd : Disjoint A (B.image (-·)) := by
    apply disjoint_left.mpr
    intro x hx hn
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
    exact not_neg hh ho (ha hx) (hb hy) rfl
  rw [rim,card_union_of_disjoint hd,card_image_of_injective _ neg_injective]

theorem rim_iff (hr : 0 < r) (hl : r < 1) (ha : ∀ x ∈ A, ‖x‖ = 1)
    (hb : ∀ x ∈ B, ‖x‖ = 1) (ht : ∀ x ∈ T, ‖x‖ = 1) (x : ℂ) :
    x ∈ rim A B ↔ x ∈ front A T r ∪ rear B T r ∧ ‖x‖ = 1 := by
  constructor
  · intro hx
    rcases mem_union.mp hx with hx|hx
    · exact ⟨mem_union_left _ (mem_union_left _ hx),ha x hx⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact ⟨mem_union_right _ (mem_insert_of_mem (mem_image_of_mem (-·)
      (show y ∈ front B T r from mem_union_left _ hy))),by rw [norm_neg,hb _ hy]⟩
  rintro ⟨hx,hu⟩
  rcases mem_union.mp hx with hx|hx
  · rcases mem_union.mp hx with hx|hx
    · exact mem_union_left _ hx
    exact False.elim (hl.ne ((moved_norm hr ht hx).symm.trans hu))
  rcases mem_insert.mp hx with rfl|hx
  · norm_num at hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [norm_neg] at hu
  rcases mem_union.mp hy with hy|hy
  · exact mem_union_right _ (mem_image_of_mem (-·) hy)
  exact False.elim (hl.ne ((moved_norm hr ht hy).symm.trans hu))

theorem unique_circle (hs : ∀ x, x ∈ S ↔ x ∈ P ∧ ‖x‖ = 1)
    (hc : P.card+5 ≤ 2*S.card) : ∀ U ⊆ P, S.card ≤ U.card → OnConic U → U = S := by
  have hs' : S ⊆ P := fun _ hx => ((hs _).mp hx).1
  intro U hu h hq
  have h₁ := card_sdiff_add_card_eq_card hs'
  have h₂ := card_le_card (sdiff_subset_sdiff hu (Subset.refl S))
  have h₃ := card_sdiff_add_card_inter U S
  have h₄ := circle_determines (by omega : 5 ≤ (U ∩ S).card)
    (fun _ hx => ((hs _).mp hx).2) hq
  exact eq_of_subset_of_card_le (fun x hx => (hs x).mpr ⟨hu hx,h₄ x hx⟩) h

structure Example (P Q S : Finset ℂ) (n k m : ℕ) : Prop where
  size₁ : P.card = n
  size₂ : Q.card = n
  disjoint : Disjoint P Q
  convex : ∀ x ∈ P, Vertex P x
  general : General Q
  directions : (crossCodes P Q).card = m
  circle : ∀ x, x ∈ S ↔ x ∈ P ∪ Q ∧ ‖x‖ = 1
  count : S.card+k = 2*n
  maximal : ∀ U ⊆ P ∪ Q, S.card ≤ U.card → OnConic U → U = S


theorem realization (hh : 0 < h) (ho : Odd h)
    (ha : A ⊆ roots h) (ht : T ⊆ roots h) (hd : Disjoint A T) (hb : B ⊆ A)
    (hk : T.card = k) (hn : A.card+k = n) (hb' : B.card+1 = A.card)
    (hl : h+2 < 2*B.card) (hn' : 2*k+4 ≤ n) :
    ∃ P Q S, Example P Q S n (2*k+1) (h+(n-k)*k) := by
  obtain ⟨r,hr,hl',hi,he⟩ := (positive.and (less.and ((perturb hh ho).and
    (edge_room (S := roots h) (fun _ h => roots_unit hh h))))).exists
  have hA (x) (hx : x ∈ A) := roots_unit hh (ha hx)
  have hB (x) (hx : x ∈ B) := hA _ (hb hx)
  have hT (x) (hx : x ∈ T) := roots_unit hh (ht hx)
  have hg := OneLayer.of_dense hh (hb.trans ha) hl
  have hinj := front_inj hh ho hr ha ht hd
  have hz := front_nz hr hA hT
  have hv := front_vertices hh hr hl' ha ht hd he
  have hdisj := rear_disjoint hb hinj hz
  have h₁ := front_card hr hl' hA hT
  have h₂ := rear_card hr hl' hB hT
  have h₃ := rim_size hh ho ha (hb.trans ha)
  have h₄ := rim_iff hr hl' hA hB hT
  refine ⟨front A T r,rear B T r,rim A B,by omega,by omega,hdisj,hv,
    rear_general hb hinj hv,?_,h₄,by omega,unique_circle h₄ ?_⟩
  · rw [palette_count hh ho hr hl' ha ht hb hg hd hi,hk,show A.card=n-k by omega]
  rw [card_union_of_disjoint hdisj]
  omega

theorem disjoint_example (hd : 2 ≤ D) (hn : 2*D+4 ≤ n) :
    ∃ P Q S m, Example P Q S n (2*D-1) m ∧ m+(D-1)^2 = D*n+(1-n%2) ∧ m ≤ D*n := by
  let h := n+(1-n%2)
  have ho : Odd h := by rw [Nat.odd_iff];unfold h;omega
  have hh : 0 < h := by unfold h;omega
  let k := D-1
  have hk : D = k+1 := by unfold k;omega
  obtain ⟨T,ht,hT⟩ := exists_subset_card_eq (show k ≤ (roots h).card by
    rw [card_roots hh];unfold h;omega)
  obtain ⟨A,ha,hA⟩ := exists_subset_card_eq (show n-k ≤ (roots h \ T).card by
    rw [card_sdiff_of_subset ht,card_roots hh];unfold h;omega)
  obtain ⟨B,hb,hB⟩ := exists_subset_card_eq (show n-k-1 ≤ A.card by omega)
  have hd' : Disjoint A T := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (ha hx)).2
  obtain ⟨P,Q,S,hg⟩ := realization hh ho (ha.trans sdiff_subset) ht hd' hb hT
    (by omega : A.card+k = n) (by omega) (by unfold h;omega) (by omega)
  have he : h+(n-k)*k+(D-1)^2 = D*n+(1-n%2) := by
    rw [show D-1 = k from rfl,hk]
    unfold h
    have hnk : n-k+k=n := by omega
    linear_combination k*hnk
  rw [show 2*D-1 = 2*k+1 by omega]
  have hm := Nat.one_le_pow 2 (D-1) (by omega)
  exact ⟨P,Q,S,_,hg,he,by omega⟩

end Duo

end Directions
