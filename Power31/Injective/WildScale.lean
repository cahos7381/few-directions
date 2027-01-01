/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WildUnit

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Exact

open Topology

theorem Drawing.scale {α I J : Type*} {l : Filter α}
    {v u v' u' : I → ℝ} {t t' : J → ℝ} {E : I → I → J → Prop}
    {V U : I → α → ℝ} {T : J → α → ℝ}
    (h : Drawing l v u t E V U T)
    {a r e d : ℝ} (ha : a ≠ 0) (hr : r ≠ 0)
    (hv : ∀ i, v' i = (r*a)*v i + e)
    (hu : ∀ i, u' i = a*u i + d)
    (ht : ∀ k, t' k = t k/r) :
    Drawing l v' u' t' E (fun i n => (r*a)*V i n + e)
      (fun i n => a*U i n + d) (fun k n => T k n/r) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i j he
    rw [hv,hv] at he
    exact h.inj (mul_left_cancel₀ (mul_ne_zero hr ha) (add_right_cancel he))
  · intro i j k he
    rw [hu,hu,hv,hv,ht,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,←mul_sub,
      ←mul_sub,h.eq _ _ _ he]
    field_simp
  · intro i
    rw [hv]
    exact (tendsto_const_nhds.mul (h.tendV i)).add_const _
  · intro i
    rw [hu]
    exact (tendsto_const_nhds.mul (h.tendU i)).add_const _
  · intro k
    rw [ht]
    exact (h.tendT k).div_const _
  · intro i j k he
    filter_upwards [h.realize _ _ _ he] with n hn
    rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,←mul_sub,←mul_sub,hn]
    field_simp

end Directions.BandGap.Lift.Exact

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open Wiring
variable {L : ℝ} {S : ℕ → Sheet B} {w : ℕ → Tail.Window} {g : ℕ → ℝ} {l t : ℤ}

def people (x : State B) (L : ℝ) := {i | |velocity x i| < L}
abbrev labels (x : State B) (L : ℝ) := bandLabels x (people x L)
abbrev joins (x : State B) (L : ℝ) := bandEdge x (people x L)
def along (x : State B) (L : ℝ) (i : people x L) : ℝ := velocity x i / L
def high (x : State B) (L : ℝ) (i : people x L) : ℝ := position x i / L
def whenAt (x : State B) (L : ℝ) (j : labels x L) : ℝ := time x j

def Secured (x : State B) (L : ℝ) : Prop :=
  (∃ W M, Exact.Repair (along x L) (high x L) (whenAt x L) (joins x L) W M) ∧
    Lift30.ClockRigidity (along x L) (whenAt x L) (joins x L)

theorem Normal.transform (hx : Normal x) (h : Recovered x z u) (hL : 0 < L) :
    ∃ a r e d : ℝ, 0 < a ∧ 0 < r ∧
      (∀ i : people x L, along x L i = (r*a)*z i+e) ∧
      (∀ i : people x L, high x L i = a*u i+d) ∧
      (∀ j : labels x L, whenAt x L j = watch x j/r) := by
  obtain ⟨α,β,hα,hX,hY⟩ := (h.affineData hx.reads hx.inj).formulas
  obtain ⟨a,hc⟩ := hx.growth
  have ha := hc.positive
  let r := clockSpeed (clockData x)
  let b := α / (a*L)
  refine ⟨b,r,velocity x 0/L-r*b*z 0,-b*u 0,div_pos hα (mul_pos ha hL),hc.clock,
    ?_,?_,fun _ => rfl⟩
  · intro i
    have hh := hc.horizontal 0 i
    rw [hX,hX] at hh
    unfold along velocity
    dsimp [r,b]
    field_simp
    linear_combination -hh
  · intro i
    rw [high,hx.normalized hc]
    dsimp [b]
    rw [hY]
    field_simp
    ring

theorem Secured.unique (hc : Secured x L) (hx : Normal x) (hL : 0 < L)
    (h : RealRead x S w z u g) (hne : NoAlgebraic x S w)
    (hi : i ∈ people x L) (hk : k ∈ people x L) (hl : l ∈ people x L)
    (ha : (system B).Swap x t i k) (hb : (system B).Swap x t i l) :
    k = l := by
  let p : people x L := ⟨i,hi⟩
  let q : people x L := ⟨k,hk⟩
  let r : people x L := ⟨l,hl⟩
  let j : labels x L := ⟨t,p,q,ha⟩
  have he : ∀ ⦃a b : people x L⦄, a ≠ b → ∃ m, joins x L a b m := by
    intro a b h'
    have hs := hx.timeOf (show a.val ≠ b.val from fun e => h' (Subtype.ext e))
    exact ⟨⟨_,a,b,hs⟩,hs⟩
  obtain ⟨⟨W,M,hf⟩,hg⟩ := hc
  obtain ⟨a,b,d,e,hα,hβ,hv,hu,ht⟩ := hx.transform h.model hL
  have hd := (h.draw hx.inj (people x L)).scale hα.ne' hβ.ne' hv hu ht
  by_contra hkl
  have hqr : q ≠ r := fun e => hkl (congrArg Subtype.val e)
  obtain ⟨s,hs,h₀,h₁,he'⟩ := hd.forced_ratio hf he hg
    (show joins x L p q j from ha) (show joins x L p r j from hb) hqr
  apply hne.unreadable h ha hb hs h₀ h₁
  filter_upwards [he'] with n hn
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,←mul_sub,←mul_sub,
    mul_left_comm s] at hn
  exact mul_left_cancel₀ (mul_ne_zero hβ.ne' hα.ne') hn

variable {P : ℕ → Finset ℂ} {D : ℕ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}

theorem Weak.exclude_normal (e : Weak h φ ν) (hl : SlowLines P D)
    (hc : ∀ᵐ x ∂((ν : Measure (State B)).restrict (system B).lone),
      ∃ᶠ L : ℕ in atTop, Secured x (L:ℝ)) :
    ∀ᵐ x ∂(ν : Measure (State B)), ¬Injective ((system B).speed x) := by
  apply e.exclude_injective
  apply (ae_restrict_iff' e.stationary.measurable_lone).mp
  filter_upwards [e.normal,hc,ae_restrict_of_ae (e.algebraic_readback hl)] with x hx hc' hr
  have h₃ : (system B).Three x :=
    ⟨0,1,2,hx.inj.ne (by decide),hx.inj.ne (by decide),hx.inj.ne (by decide)⟩
  obtain ⟨_,_,z,u,_,_,_,hs,ha⟩ := hr h₃
  intro t i k l hk hl'
  have hm (d : ℝ) := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop d)
  obtain ⟨L,hL,hp,h₀,h₁,h₂⟩ := (hc'.and_eventually ((hm 0).and
    ((hm |velocity x i|).and ((hm |velocity x k|).and (hm |velocity x l|))))).exists
  exact hL.unique hx hp hs.toRealRead ha h₀ h₁ h₂ hk hl'

end Drawing
end Directions.BandGap.Lift.Rank.Wild
