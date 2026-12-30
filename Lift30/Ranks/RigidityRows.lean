module

public import Lift30.Ranks.RigiditySetup

/-! # A nonquadratic tangent would supply a bounded sequence of obstructed windows -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths

namespace Lift30.Second

variable {K J : Type*} [TopologicalSpace K] {R : Readout K} {w : World K}
  {u τ : ℤ → ℝ}

structure BadRow (S : Scene R w u τ J) (W : Set J) (C β γ : ℝ) (m : ℕ) where
  d : J → ℝ
  A : ℤ → ℝ
  B : ℤ → ℝ
  k : J
  L : Finset J
  pos : 0 < m
  members : ∀ j ∈ L, j ∈ W ∧ |τ (S.tag j)| ≤ m
  positions : ∀ i ∈ Tail.axis (12*m), |u i/(m:ℝ)-(i:ℝ)/(m:ℝ)| ≤ 1
  bound : ∀ i ∈ Tail.axis (12*m), MarkBound A B C i
  tangent : Tangent (R.velocity w) (fun j => τ (S.tag j)/(m:ℝ)) S.edge A B d
  unit : HeavyBound (τ ∘ S.tag) d W m 1
  witness : SingleWitness (τ ∘ S.tag) d W L m β γ k

variable {S : Scene R w u τ J} {W : Set J} {η ρ M M' h g C β γ : ℝ}
  {b : Fin 6 → ℝ} {N : ℕ → ℕ}

theorem Scene.bad_rows (hb : Base R w) (hL : LabelSupply S W η ρ M)
    (hA : Row.UniformBoxes (R.velocity w) u b h g ρ M')
    {A B : ℤ → ℝ} {d : J → ℝ} (hd : Tangent (R.velocity w) (τ ∘ S.tag) S.edge A B d)
    (hn : Nonquadratic (τ ∘ S.tag) d Set.univ) :
    ∃ C β γ : ℝ, 0 < β ∧ 0 < γ ∧
      ∀ᶠ m : ℕ in atTop, Nonempty (BadRow S W C β γ m) := by
  have hD := Scene.supply hb hL hA
  obtain ⟨H,T,_,hT,ho⟩ := hD.obstruction 0 hd (S.active hb) hn
  obtain ⟨β,γ,hβ,hγ,hblocks⟩ := hL.blocks
  refine ⟨windowCost g*H,β,γ,hβ,hγ,?_⟩
  filter_upwards [hblocks,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop T),
    eventually_gt_atTop 0,S.trend.uniform_positions tendsto_id 12 1 one_pos]
    with m hm htm hp hx
  obtain ⟨L,hl,hsep⟩ := hm
  obtain ⟨δ,k,hunit,_,hw,he⟩ := ho m htm L hl β γ hβ hγ hsep
  obtain ⟨hbox,hwide⟩ := hA.window (((le_max_right M M').trans hT).trans_lt htm)
  obtain ⟨a,c,ht,hbound⟩ := he 0 hbox hwide
  refine ⟨δ,a,c,k,L,hp,fun j => (hl j).mp,hx,?_,ht,hunit,hw⟩
  intro i hi
  have hpos : (0:ℝ) < m := by positivity
  have ha : |(i:ℝ)| ≤ 12*(m:ℝ) := by
    exact_mod_cast (show |i| ≤ 12*(m:ℤ) by simpa using abs_le.mpr (mem_Icc.mp hi))
  have hr : |(i:ℝ)/(m:ℝ)| ≤ 12 := by rwa [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  have hu : |u i/(m:ℝ)| ≤ 13 := by
    have hh : |u i/(m:ℝ)-(i:ℝ)/(m:ℝ)| ≤ 1 := hx i hi
    linarith only [hh,hr,abs_sub_abs_le_abs_sub (u i/(m:ℝ)) ((i:ℝ)/m)]
  apply hbound
  rw [sub_zero]
  rwa [abs_div,abs_of_pos hpos,div_le_iff₀ hpos] at hu

namespace BadRow

variable (F : ∀ n, BadRow S W C β γ (N n)) (hN : Tendsto N atTop atTop)
  (hb : Base R w) (ht : Row.Trend τ 1) (hf : S.full)

def packet : Packet R w N τ C where
  A := fun n => (F n).A
  B := fun n => (F n).B
  c := fun n => Function.extend S.tag (F n).d (fun _ => 0)
  base := hb
  grows := hN
  trend := ht
  bounded := fun n => (F n).bound
  tangent := fun n => hf.tangent hb (F n).tangent

theorem survey : Survey S (packet F hN hb ht hf) :=
  ⟨fun n => (F n).pos,fun n => (F n).positions⟩

theorem reads (n : ℕ) :
    (fun j => (packet F hN hb ht hf).c n (S.tag j)) = (F n).d :=
  funext (fun j => S.inj.extend_apply (F n).d (fun _ => 0) j)

end BadRow

end Lift30.Second
