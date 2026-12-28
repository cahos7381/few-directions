module

public import Directions.Classification.Escape28Moves

/-!
# Energy of the union of all large windows

The angular radii are t and t/q². The minimum retained length is q.
All edges and energies in this file use ordered pairs.
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28

variable {P T : Finset ℂ} {q t B : ℝ} {a : ℕ} {d : ℂ}

def packet (P : Finset ℂ) (q t : ℝ) (d : ℂ) := edges P (node (codes P) t d) q

def remainder (P T : Finset ℂ) (q t : ℝ) :=
  long P q \ T.biUnion (packet P q t)

def factor (a : ℕ) (t : ℝ) := (1-(a:ℝ)⁻¹)^2 * (1-t^2)

theorem Size.factor_bounds (h : Size q t) (ha : 2 ≤ a) :
    0 ≤ factor a t ∧ factor a t ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := inverse_bounds ha
  have ht : t^2 ≤ 1 := by nlinarith [h.start,h.tiny,h.small]
  refine ⟨mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht),?_⟩
  exact (mul_le_of_le_one_right (sq_nonneg _) (by linarith [sq_nonneg t])).trans (by nlinarith)

theorem packet_disjoint (P : Finset ℂ) (h : Size q t) (hs : BandGap.Apart T (t/q^2)) :
    (T : Set ℂ).PairwiseDisjoint (packet P q t) := by
  have hd := nodes_disjoint (t := t) (codes P) hs (by linarith [h.scale,h.start])
  intro x hx y hy hne
  apply disjoint_left.mpr
  intro e he hf
  exact disjoint_left.mp (hd hx hy hne) (mem_edges.mp he).2 (mem_edges.mp hf).2

theorem packet_energy (hg : General P) (hn : Isotropic P) (h : Size q t) (ha : 2 ≤ a)
    (hd : d ∈ codes P) (hb : ∀ p ∈ P, ∀ y ∈ P, ‖p-y‖ ≤ B)
    (hw : 2*(a:ℝ)^2*B*q ≤ 1) :
    factor a t * lengthSum (packet P q t d) ≤
      2 * ((node (codes P) (t/q^2) d).card + 1 : ℝ) * P.card := by
  obtain ⟨u,hu,hc⟩ := unit_of_code hd
  have hp := h.pos
  have ht := h.start
  have ha₀ : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have h₁ : 0 < 1-(a:ℝ)⁻¹ := by linarith [(inverse_bounds ha).2]
  have h₂ : (1-t^2) * lengthSum (packet P q t d) ≤ form (packet P q t d) (BandGap.along u) := by
    rw [lengthSum,mul_sum]
    refine sum_le_sum fun e he => ?_
    obtain ⟨hm,hd'⟩ := mem_edges.mp he
    apply projected hu (mem_long.mp hm).1.2.2
    rw [hc]
    linarith [(mem_node.mp hd').2]
  have h₃ : packet P q t d ⊆ edges P (part (codes P) {d} t d) q := by
    have hs : BandGap.Apart {d} t := by
      intro x hx y hy hne
      simp only [Finset.mem_coe,mem_singleton] at hx hy
      exact False.elim (hne (hx.trans hy.symm))
    intro e he
    obtain ⟨hm,hd'⟩ := mem_edges.mp he
    exact mem_edges.mpr ⟨hm,node_part hs (mem_singleton_self _) hd'⟩
  have h₄ : form (packet P q t d) (BandGap.along u) ≤
      form (edges P (part (codes P) {d} t d) q) (BandGap.along u) :=
    sum_le_sum_of_subset_of_nonneg h₃ (fun _ _ _ => sq_nonneg _)
  have hw' : 2*a*(t*B) ≤ t/q^2*(q/a) := by
    field_simp
    linarith
  have hl := part_bound hg hd ha ht.le (by positivity) (by positivity) hb hw'
    {d} (BandGap.along u)
  rw [mul_div_cancel₀ _ ha₀.ne',BandGap.along,(hn _ (along_norm hu)).2] at hl
  have hv := mul_le_mul_of_nonneg_left hl h₁.le
  rw [budget,← mul_assoc,← mul_assoc,mul_left_comm (1-(a:ℝ)⁻¹) 2,
    mul_div_cancel₀ _ h₁.ne'] at hv
  rw [factor,mul_assoc, sq]
  exact (mul_le_mul_of_nonneg_left (h₂.trans h₄) (mul_nonneg h₁.le h₁.le)).trans hv

theorem large_energy (hg : General P) (hn : Isotropic P) (h : Size q t) (ha : 2 ≤ a)
    (ht : T ⊆ codes P) (hs : BandGap.Apart T (t/q^2))
    (hb : ∀ p ∈ P, ∀ y ∈ P, ‖p-y‖ ≤ B)
    (hw : 2*(a:ℝ)^2*B*q ≤ 1)
    (hl : ∀ d ∈ T, a ≤ (node (codes P) (t/q^2) d).card) :
    factor a t * lengthSum (T.biUnion (packet P q t)) ≤
      2*(1+(a:ℝ)⁻¹)*(codes P).card*P.card := by
  have hi := (inverse_bounds ha).1
  have hh : (0:ℝ) < a := by exact inv_pos.mp hi
  have hu := cap_sum (codes P) hs le_rfl
  have hv := Nat.cast_le (α := ℝ) |>.mpr hu
  rw [Nat.cast_sum] at hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*(1+(a:ℝ)⁻¹))) (by positivity))
  rw [lengthSum,sum_biUnion (packet_disjoint _ h hs),mul_sum,mul_sum,sum_mul]
  apply sum_le_sum
  intro d hd
  refine (packet_energy hg hn h ha (ht hd) hb hw).trans ?_
  have hc : 1 ≤ (a:ℝ)⁻¹*(node (codes P) (t/q^2) d).card := by
    rw [le_inv_mul_iff₀ hh, mul_one]
    exact_mod_cast hl d hd
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Directions.BandGap.Escape28
