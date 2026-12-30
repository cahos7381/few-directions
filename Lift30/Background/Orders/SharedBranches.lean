module

public import Lift30.Background.Orders.SharedBuild

/-!
# Attainment with the centre, and with independent phases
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

variable {J R W : Finset ℂ} {a g : ℕ}

theorem skew (hn : Even n) (hk : Even k) (hc : k^2+2*k+7 ≤ n)
    (hv : ‖v‖ = 1) (ho : v^(n+k^2) ≠ 1) :
    ∃ P Q S, EvenExample P Q S n k (n+k^2) ∧ Disjoint P Q ∧
      P.filter C₀ ⊆ roots (n+k^2) ∧ Q.filter C₀ ⊆ layer (n+k^2) v := by
  let h := n+k^2
  have hh : 0 < h := by unfold h;omega
  have he : Even h := hn.add (hk.pow_of_ne_zero (by decide : 2 ≠ 0))
  have hs : SymmetricAtZero (roots h) := fun _ hx => Moving.neg_root hh he hx
  have hz : 0 ∉ roots h := fun hx => unit_ne (roots_unit hh hx) rfl
  have hs' : SymmetricAtZero (layer h v) := by
    intro x hx
    rw [mem_layer hh (unit_ne hv),he.neg_pow]
    exact (mem_layer hh (unit_ne hv)).mp hx
  have hz' : 0 ∉ layer h v := fun hx => unit_ne (layer_unit hh hv hx) rfl
  have h₀ : h = n+k^2 := rfl
  have ha : Even (n-k) := by rw [Nat.even_iff] at hn hk ⊢;omega
  obtain ⟨A,hA,ha',hsA⟩ := symm_selection hs hz ha (by rw [card_roots hh];omega)
  obtain ⟨B,hB,hb',hsB⟩ := symm_selection hs' hz' ha (by rw [card_layer hh (unit_ne hv)];omega)
  have l : Layers A B h 1 v :=
    ⟨hh,norm_one,hv,by rw [unit_layer hh];exact hA,hB,by omega,by omega⟩
  obtain ⟨T,ht,hT,hsT,hd⟩ := fill_gaps hh norm_one he l.left hsA hk (by omega)
  obtain ⟨W,hw,hW,hsW,_⟩ := fill_gaps hh hv he l.right hsB hk (by omega)
  rw [unit_layer hh] at ht
  have hd' := roots_disjoint_layer hh (unit_ne hv) ho
  have hsq : k ≤ k^2 := by
    by_cases hx : k = 0
    · simp [hx]
    nlinarith [show 1 ≤ k by omega]
  obtain ⟨t,ht'⟩ := hk
  obtain ⟨P,Q,e,_,hf,hg⟩ := even_realize l hsA hsB hsT hsW ht hw (by omega : T.card = 2*t)
    (by omega) hd (hd'.mono ht hw) (by omega) (by omega : k=2*t)
    (by omega : n=A.card+k) h₀ (by omega)
  refine ⟨P,Q,A ∪ B,e,?_,by rwa [hf],by rwa [hg]⟩
  have h₁ := e.size
  have h₂ := e.size'
  have h₃ := e.count
  rw [card_union_of_disjoint (hd'.mono hA hB)] at h₃
  have h₄ := card_union_add_card_inter P Q
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

theorem hinge_centre (hn : Even n) (hk : Even k) (hc : k^2+2*k+7 ≤ n) :
    ∃ P Q, EvenExample P Q (roots (n+k^2)) n k (n+k^2) ∧
      (P ∩ Q).card + k^2+2*k = n ∧
      crossCodes (insert 0 P) (insert 0 Q) = crossCodes P Q ∧
      ∀ U ⊆ insert 0 (P ∪ Q), OnConic U → U.card+2*k+1 ≤ (insert 0 (P ∪ Q)).card := by
  obtain ⟨P,Q,e,hc',hx⟩ := hinge hn hk hc
  let h := n+k^2
  have hh : 0 < h := by unfold h;omega
  have he : Even h := hn.add (hk.pow_of_ne_zero (by decide : 2 ≠ 0))
  have hu : crossCodes (P.filter C₀) (Q.filter C₀) = roots h := by
    have hf : crossCodes (P.filter C₀) (Q.filter C₀) ⊆ roots h := by
      intro d hd
      obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_cross.mp hd
      obtain ⟨hx,h₁⟩ := mem_filter.mp hx
      obtain ⟨hy,h₂⟩ := mem_filter.mp hy
      rw [code_chord h₁ h₂ hn]
      exact Moving.neg_root hh he (mul_mem_roots hh
        ((e.circle _).mpr ⟨mem_union_left _ hx,h₁⟩) ((e.circle _).mpr ⟨mem_union_right _ hy,h₂⟩))
    exact eq_of_subset_of_card_le hf (by rw [card_roots hh];exact e.order.ge)
  have hm : roots h ⊆ crossCodes P Q := hu ▸ part (filter_subset ..) (filter_subset ..)
  refine ⟨P,Q,e,hc',Subset.antisymm ?_ (part (subset_insert ..) (subset_insert ..)),?_⟩
  · intro d hd
    obtain ⟨x,hx',y,hy',hne,rfl⟩ := mem_cross.mp hd
    rcases mem_insert.mp hx' with rfl|hp <;> rcases mem_insert.mp hy' with rfl|hq
    · exact (hne rfl).elim
    · rw [zero_sub,code_neg];exact hm (hx _ (mem_union_right _ hq))
    · rw [sub_zero];exact hm (hx _ (mem_union_left _ hp))
    exact mem_cross.mpr ⟨x,hp,y,hq,hne,rfl⟩
  have hf (x : ℂ) : x ∈ roots h ↔ x ∈ insert 0 (P ∪ Q) ∧ ‖x‖ = 1 := by
    rw [e.circle,mem_insert]
    exact ⟨fun ⟨h,u⟩ => ⟨.inr h,u⟩,fun ⟨h,u⟩ => ⟨h.resolve_left (unit_ne u),u⟩⟩
  have hm := e.count
  have hu' := card_insert_of_notMem e.nz
  have hl := card_roots hh
  have hq : (roots h).card+2*k+1 = (insert 0 (P ∪ Q)).card := by rw [hm,hu']
  intro U hU ho
  by_cases hs : (roots h).card ≤ U.card
  · rw [unique_circle hf (by unfold h at *;omega) U hU hs ho,hq]
  omega

end Duo

end Directions
