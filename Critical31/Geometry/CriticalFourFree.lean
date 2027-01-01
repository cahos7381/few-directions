/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalCones

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Coordinate-free recognition of the four-spoke hypothesis. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

theorem FourOnLine.chart (h : FourOnLine P o p q u v) (ho : Balanced P o) :
    ∃ (F : PlaneMap) (c d : ℝ), F o = 0 ∧ FourInChart (P.image F) 0 1 c d := by
  obtain ⟨F,c,d,h₀,hp,hq,hu,hv,hc,hd⟩ := h.coordinates
  have ep := h.hp.image F
  have eq := h.hq.image F
  have eu := h.hu.image F
  have ev := h.hv.image F
  have e₁ := h.pq.image F
  have e₂ := h.qu.image F
  have e₃ := h.uv.image F
  rw [h₀,hp] at ep e₁
  rw [h₀,hq] at eq e₂
  rw [h₀,hu] at eu e₃
  rw [h₀,hv] at ev
  rw [hq] at e₁
  rw [hu] at e₂
  rw [hv] at e₃
  have hb : Balanced (P.image F) 0 := h₀ ▸ ho.image F
  exact ⟨F,c,d,h₀,ep.chart,eq.chart,eu.chart,ev.chart,
    e₁.chart hb ep.chart eq.chart zero_lt_one,e₂.chart hb eq.chart eu.chart hc,
    e₃.chart hb eu.chart ev.chart hd⟩

theorem four_on_line_model (h : Critical P) (ho : Balanced P o) (hf : FourOnLine P o p q u v) :
    ∃ (F : PlaneMap) (r m n : ℕ), F o = 0 ∧ 4 ≤ r ∧ P.image F = rowModel r m n := by
  obtain ⟨F,c,d,h₀,hc⟩ := hf.chart ho
  exact h.four_chart_model ho h₀ hc

theorem four_on_line (h : Critical P) (ho : Balanced P o) (hf : FourOnLine P o p q u v) :
    Tricolumnar P := by
  obtain ⟨F,r,m,n,_,hr,he⟩ := h.four_on_line_model ho hf
  exact ⟨F,r,m,n,by omega,he⟩

theorem det_segment (h₁ : 0 < det p q) (h₂ : 0 < det q u) (h₃ : 0 < det p u)
    (ht : turn p q u = 0) : q ∈ openSegment ℝ p u := by
  have hh : det p q + det q u = det p u := by
    simp only [turn,det,sub_re,sub_im] at ht ⊢
    linarith
  refine ⟨det q u/det p u,det p q/det p u,div_pos h₂ h₃,div_pos h₁ h₃,?_,?_⟩
  · rw [←add_div,add_comm,hh,div_self h₃.ne']
  apply Complex.ext <;> simp only [add_re,add_im,smul_re,smul_im,smul_eq_mul] <;>
    field_simp <;> unfold det <;> ring

theorem four_from_dets (hp : SingleAt P 0 p) (hq : SingleAt P 0 q)
    (hu : SingleAt P 0 u) (hv : SingleAt P 0 v)
    (hpq : EmptyCone P 0 p q) (hqu : EmptyCone P 0 q u) (huv : EmptyCone P 0 u v)
    (dpq : 0 < det p q) (dqu : 0 < det q u) (duv : 0 < det u v)
    (dpu : 0 < det p u) (dqv : 0 < det q v)
    (t₁ : turn p q u = 0) (t₂ : turn q u v = 0) : FourOnLine P 0 p q u v := by
  refine ⟨?_,det_segment dpq dqu dpu t₁,det_segment dqu duv dqv t₂,hp,hq,hu,hv,hpq,hqu,huv⟩
  simp only [turn,det,sub_re,sub_im,zero_re,zero_im] at dpq ⊢
  linarith

end Directions.Critical
