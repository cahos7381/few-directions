module

public import Lift30.Background.Orders.SharedPatterns

/-!
# Realizations with prescribed union after reflection and exact direction count
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B I U : Finset ℂ} {p q x u v : ℂ} {n D h : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

variable {T S : Finset ℂ} {r : ℝ} {t k : ℕ}

def rimOrder (P Q : Finset ℂ) := (crossCodes (P.filter C₀) (Q.filter C₀)).card

theorem prescribe (hh : 0 < h) (ho : Odd h)
    (ha : A ⊆ roots h) (hb : B ⊆ roots h) (ht : T ⊆ roots h)
    (hd : Disjoint (A ∪ B) T) (hk : T.card = k) (hn : A.card+k = n)
    (hb' : B.card+1 = A.card) (hl : h+4 < 2*B.card) (hn' : 2*k+4 ≤ n) :
    ∃ P Q S, Example P Q S n (2*k+1) (h+(A ∪ B).card*k) ∧
      rimOrder P Q = h ∧ (P ∪ negs Q).card = (A ∪ B).card+k+1 := by
  obtain ⟨r,hr,hl',hi,he⟩ := (positive.and (less.and ((perturb hh ho).and
    (edge_room (S := roots h) (fun _ h => roots_unit hh h))))).exists
  have hu := union_subset ha hb
  have hA (x) (hx : x ∈ A) := roots_unit hh (ha hx)
  have hB (x) (hx : x ∈ B) := roots_unit hh (hb hx)
  have hU (x) (hx : x ∈ A ∪ B) := roots_unit hh (hu hx)
  have hT (x) (hx : x ∈ T) := roots_unit hh (ht hx)
  have h₀ : A.card ≤ (A ∪ B).card := card_le_card subset_union_left
  have hg := OneLayer.of_dense hh hu (by omega)
  have hinj := front_inj hh ho hr hu ht hd
  have hz := front_nz hr hU hT
  have hv := front_vertices hh hr hl' hu ht hd he
  have hd' := rear_disjoint (show B ⊆ A ∪ B from subset_union_right) hinj hz
  have hdisj : Disjoint (front A T r) (rear B T r) :=
    hd'.mono_left (union_subset_union subset_union_left (Subset.refl _))
  have h₁ := front_card hr hl' hA hT
  have h₂ := rear_card hr hl' hB hT
  have h₃ := rim_size hh ho ha hb
  have h₄ := rim_iff hr hl' hA hB hT
  refine ⟨front A T r,rear B T r,rim A B,⟨by omega,by omega,hdisj,?_,
    rear_general subset_union_right hinj hv,?_,h₄,by omega,unique_circle h₄ ?_⟩,?_,?_⟩
  · exact front_vertices hh hr hl' ha ht (hd.mono_left subset_union_left) he
  · rw [varied hh ho hr hl' ha hb ht (by omega) hl,
      palette_count hh ho hr hl' hu ht (Subset.refl _) hg hd hi,hk]
  · rw [card_union_of_disjoint hdisj]
    omega
  · rw [rimOrder,face hr hl' hA hT,back hr hl' hB hT]
    exact (opposite_layers hh ha hb (by omega) hl).length
  rw [folded_union,card_insert_of_notMem hz,front_card hr hl' hU hT,hk]

theorem choose_rims {s a : ℕ} (hh : 0 < h) (ha : a ≤ s) (hs : s+1 ≤ 2*a)
    (hk : s+k ≤ h) :
    ∃ A B T, A ⊆ roots h ∧ B ⊆ roots h ∧ T ⊆ roots h ∧ Disjoint (A ∪ B) T ∧
      T.card = k ∧ A.card = a ∧ B.card+1 = a ∧ (A ∪ B).card = s := by
  obtain ⟨T,ht,ht'⟩ := exists_subset_card_eq (show k ≤ (roots h).card by rw [card_roots hh];omega)
  obtain ⟨U,hu,hu'⟩ := exists_subset_card_eq (show s ≤ (roots h \ T).card by
    rw [card_sdiff_of_subset ht,card_roots hh];omega)
  obtain ⟨A,hA,hA'⟩ := exists_subset_card_eq (show a ≤ U.card by omega)
  obtain ⟨C,hC,hC'⟩ := exists_subset_card_eq (show 2*a-s-1 ≤ A.card by omega)
  let B := U \ A ∪ C
  have hB : B ⊆ U := union_subset sdiff_subset (hC.trans hA)
  have he : A ∪ B = U := by
    apply Subset.antisymm (union_subset hA hB)
    intro x hx
    by_cases h : x ∈ A
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))
  have hu₀ := hu.trans sdiff_subset
  refine ⟨A,B,T,hA.trans hu₀,hB.trans hu₀,ht,?_,ht',hA',?_,by rwa [he]⟩
  · rw [he]
    exact disjoint_left.mpr (fun _ h => (mem_sdiff.mp (hu h)).2)
  have hd : Disjoint (U \ A) C := disjoint_left.mpr
    (fun _ h h' => (mem_sdiff.mp h).2 (hC h'))
  rw [show B = U \ A ∪ C from rfl,card_union_of_disjoint hd,card_sdiff_of_subset hA]
  omega



theorem specified {s : ℕ} (ho : Odd h) (hn : 2*k+4 ≤ n) (hl : h+6+2*k < 2*n)
    (ha : n ≤ s+k) (hk : s+k ≤ h) :
    ∃ P Q S, Example P Q S n (2*k+1) (h+s*k) ∧
      rimOrder P Q = h ∧ n+unmatched P Q = s+k+1 := by
  have hh : 0 < h := by omega
  obtain ⟨A,B,T,hA,hB,hT,hd,ht,ha',hb',hU⟩ :=
    choose_rims (a := n-k) hh (by omega) (by omega) hk
  obtain ⟨P,Q,S,e,he,he'⟩ := prescribe hh ho hA hB hT hd ht
    (by omega : A.card+k = n) (by omega) (by omega) hn
  rw [hU] at e he'
  refine ⟨P,Q,S,e,he,?_⟩
  rw [unmatched,e.size₁]
  omega

theorem trade {w : ℕ} (hw : w < k) (ho : Odd (n+k*(k-w)))
    (hn : k*(k-w)+2*k+7 ≤ n) :
    ∃ P Q S, Example P Q S n (2*k+1) ((k+1)*n) ∧
      rimOrder P Q = n+k*(k-w) ∧ unmatched P Q = w+1 := by
  have ht : w ≤ k*(k-w) := by nlinarith [Nat.mul_le_mul_left k (show 1 ≤ k-w by omega)]
  obtain ⟨P,Q,S,e,he,he'⟩ := specified (s := n-k+w) ho (by omega : 2*k+4 ≤ n)
    (by omega) (by omega) (by omega)
  have h₀ : n+k*(k-w)+(n-k+w)*k = (k+1)*n := by
    linarith only [congrArg (k * ·) (show k-w+w = k by omega),
      congrArg (· * k) (show n-k+k = n by omega)]
  rw [h₀] at e
  exact ⟨P,Q,S,e,he,by omega⟩

end Duo

end Directions
