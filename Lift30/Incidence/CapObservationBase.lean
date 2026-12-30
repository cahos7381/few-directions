/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapObservation
public import Directions.Margin.Sift27Views

/-!
# Equal base directions and nonparallel base directions in an observation sample
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Corners Grid Views Views.Spread Dilations Observers

namespace CapSample

variable {P O : Finset ℂ} {I : Finset ℕ} {T : ℕ → Tri} {V : ℕ → Finset ℂ}
    {B C r c i j : ℕ} {x y : ℂ}

theorem base_scale {a b : Tri} {t : ℝ} (hd : turn a.a a.b x ≠ 0)
    (hn : x ∉ a.pts) (hm : y ∉ b.pts)
    (ht : b.b-b.a = t • (a.b-a.a)) (he : a.rays x = b.rays y) :
    y-b.a = t • (x-a.a) := by
  obtain ⟨h₁,h₂,_⟩ := Tri.outside hn
  obtain ⟨h₃,h₄,_⟩ := Tri.outside hm
  have h : det (x-a.a) (x-a.b) ≠ 0 := by
    convert hd using 2
    simp only [turn,det,sub_im,sub_re]
    ring
  simp only [Tri.rays,Prod.mk.injEq] at he
  obtain ⟨α,_,hα⟩ := factor (sub_ne_zero.mpr h₃) (sub_ne_zero.mpr h₁)
    (by rw [ray_swap y _ h₃,ray_swap x _ h₁];exact he.1.symm)
  obtain ⟨β,_,hβ⟩ := factor (sub_ne_zero.mpr h₄) (sub_ne_zero.mpr h₂)
    (by rw [ray_swap y _ h₄,ray_swap x _ h₂];exact he.2.1.symm)
  have heq : (α-t) • (x-a.a) = (β-t) • (x-a.b) := by
    rw [sub_smul,sub_smul,←hα,←hβ]
    rw [smul_sub] at ht
    simp only [smul_sub]
    linear_combination (norm:=abel) ht
  rwa [←sub_eq_zero.mp (coefficient h heq)]

theorem observer_eq (h : CapSample P O I T V B)
    (hi : i ∈ I) (hx : x ∈ V i) (hy : y ∈ V i)
    (he : (T i).rays x = (T i).rays y) : x = y := by
  have ht := base_scale (t:=1) (h.sees i hi x hx) (h.legal i hi x hx)
    (h.legal i hi y hy) (by rw [one_smul]) he
  rw [one_smul] at ht
  exact (sub_left_inj.mp ht).symm

/-- The first edge suffices, even when two rows have different third vertices. -/
def skew (T : ℕ → Tri) (i j : ℕ) : Prop :=
  det ((T i).b-(T i).a) ((T j).b-(T j).a) ≠ 0

def shared (T : ℕ → Tri) (V : ℕ → Finset ℂ) (i j : ℕ) : Finset ℂ :=
  (V i).filter fun x => ∃ y ∈ V j, (T i).rays x = (T j).rays y

theorem shared_conic (h : CapSample P O I T V B)
    (hi : i ∈ I) (hj : j ∈ I) (hd : skew T i j) :
    shared T V i j ⊆ O ∧ OnConic (shared T V i j) := by
  refine ⟨(filter_subset ..).trans (h.observers i hi),?_⟩
  have hm : ∀ x ∈ shared T V i j, ∃ y,
      Matches (T i).a (T i).b (T i).c (T j).a (T j).b (T j).c x y := by
    intro x hx
    obtain ⟨hx',y,hy,he⟩ := mem_filter.mp hx
    exact ⟨y,matched (h.legal _ hi _ hx') (h.legal _ hj _ hy) he⟩
  obtain ⟨a,b,c,d,e,f,hn,ht⟩ := through_three (h.turns _ hi) hd hm
  exact ⟨a,b,c,d,e,f,hn,fun x hx => ht _ (mem_insert_of_mem
    (mem_insert_of_mem (mem_insert_of_mem hx)))⟩

def edge (I : Finset ℕ) (T : ℕ → Tri) (p : ℂ) :=
  (T (Function.invFunOn (fun i => (T i).a) I p)).b

theorem edge_at (h : CapSample P O I T V B) (hi : i ∈ I) :
    edge I T (T i).a = (T i).b := by
  unfold edge
  rw [h.start.leftInvOn_invFunOn hi]

theorem parallel_view (h : CapSample P O I T V B) (hi : i ∈ I) (hj : j ∈ I)
    (hx : x ∈ V i) (hy : y ∈ V j)
    (hd : ¬skew T i j) (he : (T i).rays x = (T j).rays y) :
    view (Sift.signed (edge I T)) ((T i).a,x) =
    view (Sift.signed (edge I T)) ((T j).a,y) := by
  have ha := (h.triangles i hi).2.2.2.1
  have hb := (h.triangles j hj).2.2.2.1
  obtain ⟨t,ht,hs⟩ := factor (sub_ne_zero.mpr hb.symm) (sub_ne_zero.mpr ha.symm)
    ((det_iff_ray ha.symm hb.symm).mp (not_not.mp hd)).symm
  symm
  apply Sift.view_equal ht
  · rwa [h.edge_at hi,Ne,eq_comm]
  · exact base_scale (h.sees i hi x hx) (h.legal _ hi _ hx) (h.legal _ hj _ hy) hs he
  · rwa [h.edge_at hi,h.edge_at hj]

end CapSample

end Directions.BandGap.Lift

