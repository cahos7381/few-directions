/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Specialization.CGAmoebaLeaf
public import Profile31.Specialization.LCRay

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A segment argument for the open logarithmic image and the selection of a rational ray. -/

namespace ComplexGap

namespace Amoeba

open scoped Topology

open Metric

variable {d : ℕ} {q : Fin d → ℂ} {u : ℂ} {P : Form d} {L : Leaf q u P}

namespace Leaf

theorem endpoints (h : ¬L.Rigid) :
    ∃ x∈ball 0 L.r, ∃ y∈ball 0 L.r, (∀ i,(x i).re=(y i).re) ∧ (L.g x).re<(L.g y).re := by
  unfold Rigid at h
  push Not at h
  obtain ⟨x,hx,y,hy,he,hn⟩ := h
  rcases lt_or_gt_of_ne hn with hl | hl
  · exact ⟨x,hx,y,hy,he,hl⟩
  exact ⟨y,hy,x,hx,fun i => (he i).symm,hl⟩

theorem intermediate {x y : Fin d → ℂ} (hx : x∈ball 0 L.r) (hy : y∈ball 0 L.r)
    (he : ∀ i,(x i).re=(y i).re) {t : ℝ} (hl : (L.g x).re≤t) (hu : t≤(L.g y).re) :
    ∃ z∈ball 0 L.r, (∀ i,(z i).re=(x i).re) ∧ (L.g z).re=t := by
  have hs : _root_.segment ℝ x y ⊆ ball 0 L.r := (convex_ball _ _).segment_subset hx hy
  have hc : ContinuousOn (fun z => (L.g z).re) (_root_.segment ℝ x y) := by
    intro z hz
    exact (Complex.continuous_re.continuousAt.comp (L.diff z (hs hz)).continuousAt).continuousWithinAt
  obtain ⟨z,hz,ht⟩ := (convex_segment (𝕜:=ℝ) x y).isPreconnected.intermediate_value
    (left_mem_segment _ _ _) (right_mem_segment _ _ _) hc (show t ∈ _ from ⟨hl,hu⟩)
  refine ⟨z,hs hz,?_,ht⟩
  obtain ⟨a,b,_,_,hab,rfl⟩ := hz
  intro i
  simp only [Pi.add_apply,Pi.smul_apply,Complex.add_re,Complex.smul_re,smul_eq_mul,he i]
  rw [←add_mul,hab,one_mul]

theorem log_open (h : ¬L.Rigid) (c : Coord d ℝ) :
    ∃ U : Set (Coord d ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ r∈U,
      ∃ z∈ball 0 L.r, ∀ i, c i+(pt z (L.g z) i).re=r i := by
  obtain ⟨x,hx,y,hy,he,hl⟩ := endpoints h
  let p : Coord d ℝ := pt (fun i => c (some i)+(x i).re)
    (c none+((L.g x).re+(L.g y).re)/2)
  let shift (r : Coord d ℝ) (i : Fin d) : ℂ := r (some i)-p (some i)
  have hs : Tendsto shift (𝓝 p) (𝓝 0) := by
    have hh : Continuous shift := by unfold shift;fun_prop
    have hz : shift p=0 := by funext i;simp [shift]
    simpa only [hz] using (hh.continuousAt (x:=p)).tendsto
  have sx : Tendsto (fun r => x+shift r) (𝓝 p) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).add hs
  have sy : Tendsto (fun r => y+shift r) (𝓝 p) (𝓝 y) := by
    simpa using (tendsto_const_nhds (x:=y)).add hs
  have ht : Tendsto (fun r : Coord d ℝ => r none-c none) (𝓝 p)
      (𝓝 (((L.g x).re+(L.g y).re)/2)) := by
    have h := (show Continuous (fun r : Coord d ℝ => r none-c none) by fun_prop)
      |>.continuousAt (x:=p) |>.tendsto
    simpa [p] using h
  have tx := Complex.continuous_re.continuousAt.tendsto.comp
    ((L.diff x hx).continuousAt.tendsto.comp sx)
  have ty := Complex.continuous_re.continuousAt.tendsto.comp
    ((L.diff y hy).continuousAt.tendsto.comp sy)
  have hv : ∀ᶠ r in 𝓝 p, ∃ z∈ball 0 L.r, ∀ i, c i+(pt z (L.g z) i).re=r i := by
    filter_upwards [sx.eventually (isOpen_ball.mem_nhds hx),sy.eventually (isOpen_ball.mem_nhds hy),
      tx.eventually_lt ht (by linarith),ht.eventually_lt ty (by linarith)] with r ha hb ht' hu'
    have hxy (i : Fin d) : ((x+shift r) i).re=((y+shift r) i).re := by
      simp [he i]
    obtain ⟨z,hz,he',hg⟩ := intermediate ha hb hxy ht'.le hu'.le
    refine ⟨z,hz,?_⟩
    rintro (_ | i)
    · rw [pt_none,hg];ring
    rw [pt_some,he']
    simp [shift,p]
    ring
  obtain ⟨r,hr,hU⟩ := Metric.eventually_nhds_iff_ball.mp hv
  exact ⟨ball p r,isOpen_ball,⟨p,mem_ball_self hr⟩,hU⟩

theorem ray (h : ¬L.Rigid) (c : Coord d ℝ) :
    ∃ (l : ℝ) (a : Coord d ℤ) (x : Fin d → ℂ), 0<l ∧ a none≠0 ∧ x∈ball 0 L.r ∧
      (∀ i,c i+(pt x (L.g x) i).re=(a i:ℝ)*l) ∧
      Set.InjOn (weight (fun i => (a i:ℂ))) ↑P.support := by
  obtain ⟨U,ho,hn,hu⟩ := log_open h c
  obtain ⟨l,a,hl,ha,hy,hi⟩ := rational_ray P.support ho hn
  obtain ⟨x,hx,he⟩ := hu _ hy
  exact ⟨l,a,x,hl,ha,hx,he,hi⟩

end Leaf

end Amoeba

end ComplexGap

end Directions.Critical
