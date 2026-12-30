module

public import Lift30.Flows.MeasuredBoxes
public import Lift30.Ranks.ScoreFinish
public import Lift30.Flows.LabelSupply

/-! # The empirical hypotheses supply the common frames and witness bounds -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths

namespace Lift30.Second

variable {K J : Type*} [TopologicalSpace K] {R : Readout K} {w : World K}
  {u τ : ℤ → ℝ} {S : Scene R w u τ J} {W : Set J} {η ρ M M' h g : ℝ}
  {b : Fin 6 → ℝ}

def Scene.edge (S : Scene R w u τ J) (i l : ℤ) (j : J) := swap w (S.tag j) i l
def Scene.full (S : Scene R w u τ J) := ∀ t, R.activity w t = 1 → ∃ j, S.tag j = t

theorem Scene.active (S : Scene R w u τ J) (hB : Base R w) (j : J) :
    ∃ i l, i ≠ l ∧ S.edge i l j := by
  obtain ⟨i,l,he⟩ := (hB.live _).mp (S.live j)
  exact ⟨i,l,(flow K).swap_ne he,he⟩

theorem Scene.reverse (S : Scene R w u τ J) (i l : ℤ) (j : J) :
    S.edge i l j → S.edge l i j := fun h => h.symm

theorem Scene.supply (hB : Base R w) (hL : LabelSupply S W η ρ M)
    (hA : Row.UniformBoxes (R.velocity w) u b h g ρ M') :
    TangentSupply (R.velocity w) u (τ ∘ S.tag) S.edge W b h g η ρ (max M M') := by
  refine ⟨hA.centers,hB.speeds,hB.bounded,fun _ _ _ _ h₁ h₂ =>
    (flow K).swap_matching h₁ h₂,fun i l j => S.secant j i l,
    hL.active,hL.finite,hL.threshold.trans (le_max_left _ _),hL.gap,?_,?_,?_⟩
  · intro r hr
    exact hL.sparse r ((max_lt_iff.mp hr).1)
  · intro j hj ht
    obtain ⟨p,q,hv,he,hz⟩ := hL.meeting j hj ((max_lt_iff.mp ht).1)
    exact ⟨p,q,hv,he,hA.boxes _ _ (max_lt_iff.mp ht).2 hz⟩
  · intro T hT
    exact hA.centered (max_lt_iff.mp hT).2

theorem Scene.full.tangent (hs : S.full) (hb : Base R w)
    {d : J → ℝ} {A B : ℤ → ℝ} {T : ℝ}
    (hd : Tangent (R.velocity w) (fun j => τ (S.tag j)/T) S.edge A B d)
    (j i l : ℤ) (h : swap w j i l) :
    B i-B l-τ j/T*(A i-A l) =
      (R.velocity w i-R.velocity w l)*Function.extend S.tag d (fun _ => 0) j := by
  obtain ⟨k,rfl⟩ := hs j ((hb.live j).mpr ⟨i,l,h⟩)
  rw [S.inj.extend_apply]
  exact hd i l k h

variable {C : ℝ} {N : ℕ → ℕ} {P : Packet R w N τ C}

namespace Survey

variable (H : Survey S P)

theorem rich (hL : LabelSupply S W η ρ M) (k : ℕ → J)
    (hk : ∀ n, k n ∈ W) (ht : ∀ n, |τ (S.tag (k n))| ≤ N n) :
    ∃ δ : ℝ, 0 < δ ∧ H.cloud.RichLabel k δ η := by
  obtain ⟨δ,hδ,h⟩ := hL.rich
  refine ⟨δ,hδ,?_⟩
  filter_upwards [P.grows.eventually h,
    S.trend.uniform_positions P.grows 4 (1/2) (by norm_num)] with n hn hp
  obtain ⟨A,hA,hsize,he⟩ := hn _ (hk n) (ht n)
  have hpos : (0:ℝ) < N n := Nat.cast_pos.mpr (H.positive n)
  have hi : Tail.axis (4*N n) ⊆ H.cloud.window n := by
    intro i h
    change i ∈ Tail.axis (12*N n)
    simp only [Tail.axis,mem_Icc] at h ⊢
    omega
  have hx : ∀ i ∈ Tail.axis (4*N n), |(H.cloud.pt n i).1| ≤ 9/2 := by
    intro i h
    have hh : |(i:ℝ)| ≤ 4*(N n:ℝ) := by
      exact_mod_cast (show |i| ≤ 4*(N n:ℤ) by simpa using abs_le.mpr (mem_Icc.mp h))
    have hr : |(i:ℝ)/(N n:ℝ)| ≤ 4 := by rwa [abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
    change |u i/(N n:ℝ)| ≤ 9/2
    linarith only [hp i h,hr,abs_sub_abs_le_abs_sub (u i/(N n:ℝ)) ((i:ℝ)/N n)]
  refine ⟨?_,A,hA.trans hi,hsize,?_⟩
  · change |τ (S.tag (k n))/(N n:ℝ)| ≤ 1
    rw [abs_div,abs_of_pos hpos]
    exact (div_le_one hpos).mpr (ht n)
  · intro i hai
    obtain ⟨l,hl,hs,hv⟩ := he i hai
    exact ⟨l,hi hl,hs,hx i (hA hai),hx l hl,hv⟩

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem projection (V : Row.Spatial (R.velocity w) Y) :
    H.cloud.ProductLimit V.ξ := by
  have hv := V.law.moving P.grows (r:=fun _ => 0) (B:=0)
    (Eventually.of_forall (fun _ => by simp [Row.axis])) 12
  simp only [zero_add] at hv
  refine H.ranked.product hv (S.trend.uniform_positions P.grows 12) V.p ?_
  intro n i _
  change (u i/(N n:ℝ),R.velocity w i) = (u i/(N n:ℝ), V.p (V.mark i))
  rw [V.agrees]

end Survey
end Lift30.Second
