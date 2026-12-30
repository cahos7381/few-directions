module

public import Addenda.Limits.ScaleTriangle

/-!
# Compact normalization by a maximal triangle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Scale

open scoped Classical
open Gauge Parcel Atlas
variable {ι : Type} {S A B : Finset ι} {x y z u v : ι → ℂ} {i j k l o r₁ r₂ : ι}
  {a b c d t : ℂ} {D E : Finset ℂ} {n m r : ℕ}

open Filter
open scoped Topology
variable {α : Type} {F : Filter α} {w : α → ι → ℂ} {g : α → ι → ℂ}

variable [Fintype ι]

structure Box (x y : ι → ℂ) : Prop where
  left : ∀ i, ‖x i‖ ≤ 1
  right : ∀ i, ‖y i‖ ≤ 1
  anchor : ∃ i j k, wedge x y i j k = 1

theorem exists_box (h : spans univ x y) : ∃ u v, data x y u v ∧ Box u v := by
  obtain ⟨o,ho,i,hi,j,hj,hn⟩ := h
  obtain ⟨⟨a,b⟩,_,hh⟩ := (univ : Finset (ι × ι)).exists_max_image
    (fun p => ‖wedge x y o p.1 p.2‖) ⟨(i,j),mem_univ _⟩
  have hb (r s) : ‖wedge x y o r s‖ ≤ ‖wedge x y o a b‖ := hh (r,s) (mem_univ _)
  have hp := lt_of_lt_of_le (norm_pos_iff.mpr hn) (hb i j)
  have hz := norm_pos_iff.mp hp
  refine ⟨_,_,coordinates hz,⟨?_,?_,⟨o,a,b,(cram hz).area⟩⟩⟩
  · intro k
    rw [row₁,norm_div,div_le_iff₀ hp,one_mul]
    exact hb k b
  intro k
  rw [row₂,norm_div,div_le_iff₀ hp,one_mul]
  exact hb a k

theorem Box.in_ball (h : Box x y) :
    (x,y) ∈ Metric.closedBall (0 : (ι → ℂ) × (ι → ℂ)) 1 := by
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr h.left,
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr h.right⟩

theorem Box.cluster {p : ℕ → (ι → ℂ) × (ι → ℂ)} (h : ∀ n, Box (p n).1 (p n).2) :
    ∃ x y : ι → ℂ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      follows univ (fun n => (p (φ n)).1) x atTop ∧
      follows univ (fun n => (p (φ n)).2) y atTop := by
  obtain ⟨q,_,φ,hφ,hp⟩ := (isCompact_closedBall _ _).tendsto_subseq
    (x:=p) (fun n => (h n).in_ball)
  exact ⟨q.1,q.2,φ,hφ,fun i _ => tendsto_pi_nhds.mp (continuous_fst.tendsto q |>.comp hp) i,
    fun i _ => tendsto_pi_nhds.mp (continuous_snd.tendsto q |>.comp hp) i⟩

theorem box_spans [F.NeBot] (h : ∀ a, Box (w a) (g a))
    (hx : follows univ w x F) (hy : follows univ g y F) : spans univ x y := by
  by_contra hh
  have he (i j k : ι) : wedge x y i j k = 0 :=
    by_contra fun he => hh ⟨i,mem_univ _,j,mem_univ _,k,mem_univ _,he⟩
  have hu (i j k : ι) : Tendsto (fun a => wedge (w a) (g a) i j k) F (𝓝 (wedge x y i j k)) :=
    (((hx _ (mem_univ j)).sub (hx _ (mem_univ i))).mul
      ((hy _ (mem_univ k)).sub (hy _ (mem_univ i)))).sub
      (((hx _ (mem_univ k)).sub (hx _ (mem_univ i))).mul
      ((hy _ (mem_univ j)).sub (hy _ (mem_univ i))))
  have hv : ∀ᶠ a in F, ∀ i j k, wedge (w a) (g a) i j k ≠ 1 := by
    simp only [eventually_all]
    exact fun i j k => (hu i j k).eventually_ne (by rw [he]; exact zero_ne_one)
  obtain ⟨a,ha⟩ := hv.exists
  obtain ⟨i,j,k,he⟩ := (h a).anchor
  exact ha i j k he

end Scale

end Directions
