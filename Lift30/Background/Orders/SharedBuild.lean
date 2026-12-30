module

public import Lift30.Background.Orders.SharedEven

/-!
# Realizing prescribed even configurations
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

structure EvenExample (P Q S : Finset ℂ) (n k h : ℕ) : Prop where
  size : P.card = n
  size' : Q.card = n
  convex : ∀ x ∈ P, Vertex P x
  nz : 0 ∉ P ∪ Q
  order : rimOrder P Q = h
  directions : (crossCodes P Q).card ≤ (k+1)*n
  circle : ∀ x, x ∈ S ↔ x ∈ P ∪ Q ∧ ‖x‖ = 1
  count : S.card+2*k = (P ∪ Q).card
  maximal : ∀ U ⊆ P ∪ Q, S.card ≤ U.card → OnConic U → U = S

theorem even_realize (l : Layers A B h 1 v) (ha : SymmetricAtZero A) (hb : SymmetricAtZero B)
    (ht : SymmetricAtZero T) (hw : SymmetricAtZero W)
    (h₁ : T ⊆ roots h) (h₂ : W ⊆ layer h v) (h₃ : T.card = 2*t) (h₄ : W.card = 2*t)
    (hd : Disjoint A T) (hd' : Disjoint T W) (he : A.card = B.card)
    (hk : k = 2*t) (hn : n = A.card+k) (hh : h = n+k^2) (hc : 2*k+6 ≤ A.card) :
    ∃ P Q, EvenExample P Q (A ∪ B) n k h ∧
      (∀ x ∈ P ∪ Q, code x ∈ roots h ∨
        code x ∈ (layer h v).image code) ∧ P.filter C₀ = A ∧ Q.filter C₀ = B := by
  obtain ⟨r,hr,hl,hx⟩ := (positive.and (less.and
    (edge_room (S := roots h) (fun _ h => roots_unit l.pos h)))).exists
  let P := front A T r
  let Q := front B W r
  have hA (x) (hx : x ∈ A) := l.arc.unit hx
  have hB (x) (hx : x ∈ B) := l.swap.arc.unit hx
  have hT (x) (hx : x ∈ T) := roots_unit l.pos (h₁ hx)
  have hW (x) (hx : x ∈ W) := layer_unit l.pos l.unit' (h₂ hx)
  have h₅ : P.card = n := by rw [front_card hr hl hA hT];omega
  have h₆ : Q.card = n := by rw [front_card hr hl hB hW];omega
  have h₇ : P.filter C₀ = A := face hr hl hA hT
  have h₈ : Q.filter C₀ = B := face hr hl hB hW
  have hz : 0 ∉ P ∪ Q := fun h => (mem_union.mp h).elim (front_nz hr hA hT) (front_nz hr hB hW)
  have hS : (P ∪ Q).filter C₀ = A ∪ B := by rw [filter_union,h₇,h₈]
  have hC (x) : x ∈ A ∪ B ↔ x ∈ P ∪ Q ∧ ‖x‖ = 1 := by rw [←hS,mem_filter]
  have hE : P ∪ Q = front (A ∪ B) (T ∪ W) r := by
    unfold P Q front moved
    rw [image_union,union_union_union_comm]
  have h₉ : (A ∪ B).card+2*k = (P ∪ Q).card := by
    have hu x (hx : x ∈ A ∪ B) := (mem_union.mp hx).elim (hA x) (hB x)
    have hu' x (hx : x ∈ T ∪ W) := (mem_union.mp hx).elim (hT x) (hW x)
    rw [hE,front_card hr hl hu hu',card_union_of_disjoint hd']
    omega
  have hm : A.card ≤ (A ∪ B).card := card_le_card subset_union_left
  refine ⟨P,Q,⟨h₅,h₆,front_vertices l.pos hr hl l.roots h₁ hd hx,hz,?_,?_,hC,h₉,
    unique_circle hC (by omega)⟩,?_,h₇,h₈⟩
  · rw [rimOrder,h₇,h₈,l.length]
  · apply (even_tally l ha hb ht hw h₁ h₂ h₃ h₄ hr).trans
    rw [←he,hh,hn,hk]
    exact le_of_eq (by ring)
  intro x hx
  rw [hE] at hx
  rcases mem_union.mp hx with hx|hx
  · rcases mem_union.mp hx with hx|hx
    · left
      rw [code_unit (hA x hx),pow_two]
      exact mul_mem_roots l.pos (l.roots hx) (l.roots hx)
    exact .inr (mem_image_of_mem _ (l.right hx))
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [code_smul _ hr.ne']
  rcases mem_union.mp hy with hy|hy
  · left
    rw [code_unit (hT y hy),pow_two]
    exact mul_mem_roots l.pos (h₁ hy) (h₁ hy)
  exact .inr (mem_image_of_mem _ (h₂ hy))



theorem fill_gaps (hh : 0 < h) (hu : ‖u‖ = 1) (he : Even h) (ha : A ⊆ layer h u)
    (hs : SymmetricAtZero A) (hk : Even k) (hc : A.card+k ≤ h) :
    ∃ T ⊆ layer h u, T.card = k ∧ SymmetricAtZero T ∧ Disjoint A T := by
  have hg : SymmetricAtZero (layer h u) := by
    intro x hx
    rw [mem_layer hh (unit_ne hu),he.neg_pow]
    exact (mem_layer hh (unit_ne hu)).mp hx
  have hn : 0 ∉ layer h u \ A := fun hx => unit_ne (layer_unit hh hu (mem_sdiff.mp hx).1) rfl
  have ht : k ≤ (layer h u \ A).card := by
    rw [card_sdiff_of_subset ha,card_layer hh (unit_ne hu)]
    omega
  obtain ⟨T,ht,h₁,h₂⟩ := symm_selection (anti_sdiff hg hs) hn hk ht
  exact ⟨T,ht.trans sdiff_subset,h₁,h₂,disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (ht h')).2 h⟩

theorem unit_layer (hh : 0 < h) : layer h 1 = roots h := by
  ext x
  rw [mem_layer hh one_ne_zero,one_pow,mem_roots hh]

theorem hinge (hn : Even n) (hk : Even k) (hc : k^2+2*k+7 ≤ n) :
    ∃ P Q, EvenExample P Q (roots (n+k^2)) n k (n+k^2) ∧
      (P ∩ Q).card + k^2+2*k = n ∧ (∀ x ∈ P ∪ Q, code x ∈ roots (n+k^2)) := by
  have hsq : k ≤ k^2 := by
    by_cases hx : k = 0
    · simp [hx]
    nlinarith [show 1 ≤ k by omega]
  let h := n+k^2
  have hh : 0 < h := by unfold h;omega
  have he : Even h := hn.add (hk.pow_of_ne_zero (by decide : 2 ≠ 0))
  have hg := (hk.pow_of_ne_zero (by decide : 2 ≠ 0)).add hk
  have hs : SymmetricAtZero (roots h) := fun _ hx => Moving.neg_root hh he hx
  have hz : 0 ∉ roots h := fun hx => unit_ne (roots_unit hh hx) rfl
  have ho : h = n+k^2 := rfl
  have hz' := card_roots hh
  obtain ⟨A,B,ha,hb,ha',hb',hu,hA,hB⟩ := paired_holes hs hz hg (by omega)
  have l : Layers A B h 1 1 := by
    rw [←unit_layer hh] at ha hb
    exact ⟨hh,norm_one,norm_one,ha,hb,by omega,by omega⟩
  obtain ⟨T,ht,hT,hsT,hd⟩ := fill_gaps hh norm_one he l.left hA hk (by omega)
  obtain ⟨W,hw,hW,hsW,hd'⟩ := fill_gaps hh norm_one he l.right hB hk (by omega)
  rw [unit_layer hh] at ht
  have hd₁ : Disjoint T W := by
    apply disjoint_left.mpr
    intro x hx hy
    have hm := ht hx
    rw [←hu] at hm
    exact (mem_union.mp hm).elim (fun h => disjoint_left.mp hd h hx)
      (fun h => disjoint_left.mp hd' h hy)
  obtain ⟨t,ht'⟩ := hk
  obtain ⟨P,Q,e,h₀,_,_⟩ := even_realize l hA hB hsT hsW ht hw (by omega : T.card = 2*t)
    (by omega) hd hd₁ (by omega) (by omega : k=2*t) (by omega : n=A.card+k) ho (by omega)
  rw [hu] at e
  have := card_union_add_card_inter P Q
  have := e.size
  have := e.size'
  have := e.count
  refine ⟨P,Q,e,by omega,?_⟩
  intro x hx
  rcases h₀ x hx with hc|hc
  · exact hc
  rw [unit_layer hh] at hc
  obtain ⟨y,hy,he⟩ := mem_image.mp hc
  rw [←he,code_unit (roots_unit hh hy),pow_two y]
  exact mul_mem_roots hh hy hy

end Duo

end Directions
