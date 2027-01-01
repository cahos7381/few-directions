/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Fill.CGFillBlock

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Fill

/-! Exact filling at arbitrary cardinality. Each leftover site costs
at most one for translation and one for dilation. -/

variable {A B : Finset ℂ} {q : ℂ} {H n k : ℕ}

def cost (A : Finset ℂ) (q : ℂ) : ℕ := 1 + edge (·+1) A + edge (q*·) A

theorem edge_le (f : ℂ → ℂ) (A : Finset ℂ) : edge f A ≤ A.card :=
  (card_le_card sdiff_subset).trans card_image_le

theorem add_points (hs : B ⊆ A) (f : ℂ → ℂ) :
    edge f A ≤ edge f B + (A \ B).card := by
  have he : B ∪ (A \ B) = A := by rw [union_sdiff_self_eq_union,union_eq_right.mpr hs]
  have hu := edge_union f B (A \ B)
  rw [he] at hu
  exact hu.trans (Nat.add_le_add_left (edge_le ..) _)

theorem extend (hk : 2 ≤ k) (hb : B.card ≤ k-2) :
    ∃ A : Finset ℂ, 0 ∈ A ∧ 1 ∈ A ∧ A.card = k ∧ B ⊆ A := by
  have hh : (insert 0 (insert 1 B)).card ≤ k := by
    have hu := card_insert_le 1 B
    have hv := card_insert_le 0 (insert 1 B)
    omega
  obtain ⟨A,hA,he⟩ := Infinite.exists_superset_card_eq _ k hh
  exact ⟨A,hA (mem_insert_self ..),hA (mem_insert_of_mem (mem_insert_self ..)),
    he,fun _ hx => hA (mem_insert_of_mem (mem_insert_of_mem hx))⟩

theorem finite (hq : 1 < ‖q‖) (hk : 2 ≤ k) (hn : 1 ≤ n) (hH : 2 ≤ H)
    (hs : n^3 * (digits H q n).card ≤ k) :
    ∃ A : Finset ℂ, 0 ∈ A ∧ 1 ∈ A ∧ A.card = k ∧
      (cost A q:ℝ) ≤ (k:ℝ)*(1/(n:ℝ)+1/(H:ℝ)+5/(n:ℝ)^2) := by
  let l := n*(digits H q n).card
  have hp : 0 < l := Nat.mul_pos hn (card_pos.mpr ⟨0,digit_zero hH q n⟩)
  have hs' : l*n^2 ≤ k := by
    rw [mul_comm,show l=n*(digits H q n).card from rfl,←mul_assoc,←pow_succ]
    exact hs
  obtain ⟨B,hb,ht,hd⟩ := many hq n H ((k-2)/l)
  change B.card=(k-2)/l*l at hb
  have hbk : B.card ≤ k-2 := hb.trans_le (Nat.div_mul_le_self ..)
  obtain ⟨A,h₀,h₁,ha,hsu⟩ := extend hk hbk
  have hmiss : 1+2*(A \ B).card ≤ 5*l := by
    have hsum := card_sdiff_add_card_eq_card hsu
    have hrem := Nat.mod_add_div' (k-2) l
    have hl := Nat.mod_lt (k-2) hp
    omega
  have hc : cost A q ≤ edge (q*·) B + edge (·+1) B + 5*l := by
    have ht' := add_points hsu (·+1)
    have hd' := add_points hsu (q*·)
    unfold cost
    omega
  have hd' : (edge (q*·) B:ℝ) ≤ (k:ℝ)/n := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<n),mul_comm]
    exact_mod_cast hd.trans (show B.card ≤ k by omega)
  have ht' : (edge (·+1) B:ℝ) ≤ (k:ℝ)/H := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<H),mul_comm]
    exact_mod_cast ht.trans (show B.card ≤ k by omega)
  have hl : (l:ℝ) ≤ (k:ℝ)/(n:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<(n:ℝ)^2)]
    exact_mod_cast hs'
  refine ⟨A,h₀,h₁,ha,?_⟩
  have he : (cost A q:ℝ) ≤ (edge (q*·) B:ℝ) + edge (·+1) B + 5*l := by exact_mod_cast hc
  simp only [div_eq_mul_inv] at hd' ht' hl ⊢
  linarith only [he,hd',ht',hl]

end Directions.Critical.ComplexGap.Fill
