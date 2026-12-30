/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuMaxGraph

/-!
# Equality forces simultaneous antipodes
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion
open scoped ComplexConjugate

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {F G : Form} {h m : ℕ}

variable {u v s t : ℂ}

theorem Chart.pullback (d : Chart T x y m F G) (hc : 2 < T.card)
    (hu : u ∈ roots (2*m)) (hv : v ∈ roots (2*m))
    (hg : G.Holds (u^(m+2)) (v^(m+2))) : F.Holds u v := by
  have hh : 0 < 2*m := by obtain ⟨k,hk⟩ := d.odd; omega
  have he := twice_coprime d.odd
  by_contra hn
  have hz : u*(v*F.a)+v*F.b - (u*F.c+F.d) ≠ 0 := by
    intro h
    apply hn
    unfold Form.Holds
    linear_combination h
  obtain ⟨f,hf,ha⟩ := transport hh he hz
  let H : Form := ⟨f F.a,f F.b,f F.c,f F.d⟩
  have hr (i) (hi : i ∈ T) : H.Holds (x i^(m+2)) (y i^(m+2)) := by
    have h : x i*(y i*F.a)+y i*F.b = x i*F.c+F.d := by
      have h' := d.holds i hi
      unfold Form.Holds at h'
      linear_combination h'
    have h' := congrArg f h
    rw [map_add,map_add,ha _ (d.hx i hi),ha _ (d.hy i hi),
      ha _ (d.hy i hi),ha _ (d.hx i hi)] at h'
    simp only [H,Form.Holds]
    linear_combination h'
  have hi : Set.InjOn (fun i => x i^(m+2)) ↑T := fun _ hi _ hj h =>
    d.hi hi hj (Polar.injective_power hh he (d.hx _ hi) (d.hx _ hj) h)
  have hj : Set.InjOn (fun i => y i^(m+2)) ↑T := fun _ hi _ hj h =>
    d.hj hi hj (Polar.injective_power hh he (d.hy _ hi) (d.hy _ hj) h)
  have hv' := Form.compare hi hj d.moved.top hc hr d.power _ _ hg
  rw [map_sub,map_add,map_add,ha _ hu,ha _ hv,ha _ hv,ha _ hu] at hf
  simp only [H, Form.Holds] at hv'
  exact one_ne_zero (by linear_combination hv' - hf)

theorem fourth_pair {U : Finset ℂ} (d : Chart U id (value F) m F G) (hc : U.card = 14)
    (hs : Sign s) (ht : Sign t) (he : (cell U id (value F) m s t).card = 3) :
    ∃ z ∈ roots (2*m), value F z ∈ roots (2*m) ∧ F.Holds z (value F z) ∧
      F.Holds (-z) (-value F z) := by
  have hm : 0 < m := by obtain ⟨k,hk⟩ := d.odd; omega
  have hh : 0 < 2*m := by omega
  have ha := d.neighbour hc hs ht he
  have hb := d.swap_chart.neighbour hc ht hs (by rwa [← swap_cell])
  let W := cell U id (value F) m s t
  have hx (i) (hi : i ∈ W) : i^m = s := (mem_cell.mp hi).2.1
  have hy (i) (hi : i ∈ W) : value F i ^ m = t := (mem_cell.mp hi).2.2
  have hF (i) (hi : i ∈ W) := d.holds i (mem_cell.mp hi).1
  have hG (i) (hi : i ∈ W) := d.transformed hi
  obtain ⟨z,hz,hz',hv⟩ := ha.extra d.proper hm he hs hx hF hG
  have hz₀ : z ∉ W := fun hi => sign_distinct hs (hz'.symm.trans (hx z hi))
  have hf (i) (hi : i ∈ insert z W) : F.Holds i (value F i) := by
    rcases mem_insert.mp hi with rfl|h
    · exact d.toSample.defined hh (by omega) (roots_unit hh hz)
    exact hF i h
  have hq (i) (hi : i ∈ insert z W) :
      (G.scale s t).Holds (i^2) (value F i^2) := by
    rcases mem_insert.mp hi with rfl|h
    · exact hv _ (hf _ (mem_insert_self ..))
    exact hG i h
  have hj : Set.InjOn (value F) ↑(insert z W) := by
    intro i hi j hj he'
    exact d.proper.inject (hf i hi) (by rw [he']; exact hf j hj)
  have hk : (insert z W).card = 4 := by rw [card_insert_of_notMem hz₀]; exact congrArg (·+1) he
  have hp := (factors (y := id) hj hk d.swap_chart.moved d.swap_chart.proper
    d.swap_chart.mixed ht hs (fun i hi => swap_iff.mpr (hf i hi))
    (fun i hi => Form.scale_iff.mpr (swap_iff.mpr (Form.scale_iff.mp (hq i hi))))).2
  rw [prod_insert hz₀] at hp
  have hw := hb.forced ht hy he hp
  have hw' := sign_roots hm ht hw
  have negmem (v : ℂ) (h : v ∈ roots (2*m)) : -v ∈ roots (2*m) := by
    rw [mem_roots hh,(even_two_mul m).neg_pow,(mem_roots hh).mp h]
  refine ⟨z,hz,hw',hf z (mem_insert_self ..),d.pullback (by omega) (negmem z hz) (negmem _ hw') ?_⟩
  have ho : Odd (m+2) := d.odd.add_even (by decide)
  rw [ho.neg_pow,ho.neg_pow,pow_add,pow_add,hz',hw,neg_mul,neg_mul,neg_neg,neg_neg]
  exact Form.scale_iff.mp (hq z (mem_insert_self ..))

theorem twice_antipodal (d : Sample T x y (2*m) F) (hm : Odd m) (hc : T.card = 14) :
    ∃ i ∈ T, F.Holds (-x i) (-y i) := by
  have hh : 0 < 2*m := by obtain ⟨k,hk⟩ := hm; omega
  have hd := d.domain hh hc
  have hn : (dom F (2*m)).card = 14 := by rw [← hd,card_image_of_injOn d.hi,hc]
  obtain ⟨G,g⟩ := (graph_sample (h := 2*m) d.proper d.mixed).chart hm (by omega)
  obtain ⟨s,t,hs,ht,he⟩ := g.three hn
  obtain ⟨z,hz,hw,hf,hf'⟩ := fourth_pair g hn hs ht he
  have hz' : z ∈ dom F (2*m) := mem_filter.mpr ⟨hz,_,hw,hf⟩
  rw [← hd] at hz'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz'
  rw [value_eq d.proper (d.holds i hi)] at hf'
  exact ⟨i,hi,hf'⟩

/-- Equality forces simultaneous antipodes, before any coordinate
changes. Odd orders cannot achieve fourteen. -/
theorem maximal_antipodal (d : Sample T x y h F) (hh : 0 < h) (hc : T.card = 14) :
    ∃ i ∈ T, F.Holds (-x i) (-y i) := by
  induction h using Nat.strong_induction_on generalizing x y F with
  | ind h ih =>
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd m with he|he
      · by_contra! hn
        obtain ⟨u,v,hu,hv,hs⟩ := descend d (by omega) he (d.free hh hn) (by omega)
        obtain ⟨i,hi,hi'⟩ := ih m (by omega) (rescale d hu hv hs) (by omega)
        rw [Form.scale_iff,mul_neg,mul_neg,inv_mul_cancel_left₀ hu,inv_mul_cancel_left₀ hv] at hi'
        exact hn i hi hi'
      exact twice_antipodal d he hc
    have := d.odd he
    omega

end Directions.BandGap.Lift.Fu
