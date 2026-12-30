/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftSight

/-!
# Open neighborhoods of stars with separated velocities
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Incidence

open MeasureTheory Topology Function Rank
open Directions.LatticeGap


variable {a b c d : Point} {α : Type*} {f : Filter α} {x y t : α → Point} {p : α → ℝ}

theorem gap_near (h : gap 0 a b) (hp : Tendsto p f (𝓝 0))
    (hx : Tendsto x f (𝓝 a)) (hy : Tendsto y f (𝓝 b)) :
    ∀ᶠ i in f, gap (p i) (x i) (y i) :=
  hp.eventually_lt (hy.fst_nhds.sub hx.fst_nhds).abs h

theorem ray_limit (h : gap 0 a b) (hx : Tendsto x f (𝓝 a)) (hy : Tendsto y f (𝓝 b)) :
    Tendsto (fun i => ray (x i) (y i)) f (𝓝 (ray a b)) :=
  (hy.snd_nhds.sub hx.snd_nhds).div (hy.fst_nhds.sub hx.fst_nhds) (abs_pos.mp h)

theorem split_near (hab : gap 0 a b) (hac : gap 0 a c) (hne : ray a b ≠ ray a c)
    (hx : Tendsto x f (𝓝 a)) (hy : Tendsto y f (𝓝 b)) (ht : Tendsto t f (𝓝 c)) :
    ∀ᶠ i in f, ray (x i) (y i) ≠ ray (x i) (t i) :=
  (((ray_limit hab hx hy).sub (ray_limit hac hx ht)).eventually_ne
    (sub_ne_zero.mpr hne)).mono fun _ hh => sub_ne_zero.mp hh

theorem Fan.neighborhoods (h : Fan 0 a b c d) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ A ∈ 𝓝 a, ∃ B ∈ 𝓝 b, ∃ C ∈ 𝓝 c, ∃ D ∈ 𝓝 d,
      ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, ∀ t ∈ D, Fan δ x y z t := by
  let L := (𝓝[>] (0:ℝ)) ×ˢ (𝓝 a ×ˢ 𝓝 b ×ˢ 𝓝 c ×ˢ 𝓝 d)
  have hp : Tendsto Prod.fst L (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have ha : Tendsto (fun w => w.2.1) L (𝓝 a) := tendsto_fst.comp tendsto_snd
  have hb : Tendsto (fun w => w.2.2.1) L (𝓝 b) := tendsto_fst.comp (tendsto_snd.comp tendsto_snd)
  have hc : Tendsto (fun w => w.2.2.2.1) L (𝓝 c) :=
    tendsto_fst.comp (tendsto_snd.comp (tendsto_snd.comp tendsto_snd))
  have hd : Tendsto (fun w => w.2.2.2.2) L (𝓝 d) :=
    tendsto_snd.comp (tendsto_snd.comp (tendsto_snd.comp tendsto_snd))
  have he : ∀ᶠ w in L, Fan w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2 := by
    filter_upwards [gap_near h.ab hp ha hb,gap_near h.ac hp ha hc,gap_near h.ad hp ha hd,
      gap_near h.bc hp hb hc,gap_near h.bd hp hb hd,gap_near h.cd hp hc hd,
      split_near h.ab h.ac h.left ha hb hc,split_near h.ab h.ad h.right ha hb hd,
      split_near h.ac h.ad h.ends ha hc hd] with w h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩
  obtain ⟨U,hU,R,hR,hr⟩ := Filter.mem_prod_iff.mp he
  obtain ⟨A,hA,S,hS,hs⟩ := Filter.mem_prod_iff.mp hR
  obtain ⟨B,hB,T,hT,ht⟩ := Filter.mem_prod_iff.mp hS
  obtain ⟨C,hC,D,hD,hu⟩ := Filter.mem_prod_iff.mp hT
  obtain ⟨δ,hδ,hδ'⟩ := Filter.nonempty_of_mem (Filter.inter_mem hU self_mem_nhdsWithin)
  refine ⟨δ,hδ',A,hA,B,hB,C,hC,D,hD,fun x hx y hy z hz t ht' => ?_⟩
  exact @hr (δ,x,y,z,t)
    ⟨hδ,@hs (x,y,z,t) ⟨hx,@ht (y,z,t) ⟨hy,@hu (z,t) ⟨hz,ht'⟩⟩⟩⟩

end Directions.BandGap.Lift.Incidence
