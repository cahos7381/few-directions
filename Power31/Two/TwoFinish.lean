/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoExclude

/-!
# No exactly two-speed component under the observer supply
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F G Z : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J B W I b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Shelves

def Observed (P : ℕ → Finset ℂ) (E : ℕ → Finset (ℂ × ℂ)) : Prop :=
  ∀ q : ℕ, ∃ H : ℕ, ∀ᶠ N in atTop, ∃ L : ℕ, ∀ b : ℕ, ∀ᶠ n in atTop,
    Windows (P n) (E n) N q H L b

theorem Colors.impossible {P X Y : ℕ → Finset ℂ} {E F : ℕ → Finset (ℂ × ℂ)}
    {B l : ℕ → ℕ} (h : Colors P X Y E F B K d)
    (hK : 0 < K) (hc : ∀ n, Rank.Projection.Clean (P n))
    (hsize : Tendsto (fun n => (P n).card) atTop atTop)
    (hn : ∀ n, (Directions.lines (P n)).card ≤ D*(P n).card)
    (hB : Tendsto B atTop atTop) (hl : Tendsto l atTop atTop)
    (hpacket : ∀ q, ∀ᶠ n in atTop,
      q*(packets (P n) (l n) (l n) (B n-1)).card ≤ (P n).card^2)
    (hrare : ∀ J > 0, ∀ q, ∃ m, ∀ᶠ n in atTop,
      q*(lit (P n) J m).card ≤ (P n).card^2)
    (ho : Observed P E) : False := by
  let C := control K d
  obtain ⟨H,hH⟩ := ho (screenCost D (leftDensity d) C)
  obtain ⟨I,J,W,hi,hj,hv⟩ :=
    inverses (budget K d) (inverseCost D d) (H*width C) (Nat.succ_pos _)
  let R := 4*I*budget K d
  obtain ⟨A,M,ha⟩ := depths D K d R
  obtain ⟨m,hm⟩ := hrare J hj (rareCost d)
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 6).and
    (h.lines A (charge K C M) (testCost d) ha.pos (charge_pos ..))).exists
  have hpos := Nat.mul_pos (ha.pos.trans_le ha.tall) (show 0 < k by omega)
  have h₁ : Tendsto (fun a : ℕ => M*k*a) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hpos) tendsto_id
  have h₂ : Tendsto (fun T : ℕ => width C*T) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) tendsto_id
  obtain ⟨a,hT,hv',L,hw⟩ := (h₁.eventually ((eventually_ge_atTop (4*I*k)).and
    ((hv m).and (h₂.eventually hH)))).exists
  let T := M*k*a
  obtain ⟨b,hb,hR⟩ := ((eventually_ge_atTop (k^2)).and
    (h.catches (width C*T+L) W (testCost d) (charge K C T) (charge_pos ..))).exists
  suffices ∀ᶠ _n : ℕ in atTop, False from this.exists.choose_spec
  filter_upwards [h.block,h.dense,hm,hpacket (rareCost d),hk',hR,hw b,
    hB.eventually (eventually_gt_atTop 0),
    hl.eventually (eventually_ge_atTop (2*(width C*T)+L)),
    hsize.eventually (eventually_ge_atTop T)] with n h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
  exact exclude (hc n) h₃ (hn n) h₄ hK h₅ h₆ h₇ h₈ h₉ hv' hi le_rfl hT
    h₁₀ h₁₁ hk hb ha h₁₂ (dvd_mul_right ..)

end Directions.BandGap.Lift.TwoObserver

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw
open Projection (point point_spec point_injective sites live sites_card mem_sites)
namespace Drawing

variable {B : ℝ}

open Wiring
open Projection (spot)


open Shelves
variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)} {x : State B} {S : ℕ → Sheet B} {w : ℕ → Tail.Window}
  {D L k C j : ℕ}

open TwoObserver

theorem Pool.observed {z : ℤ} {W : ℕ → Finset Tail.Window} (hw : Pool S z W) :
    TwoObserver.Observed (fun n => (S n).points) (fun n => Drawing.crossings (S n) z (W n)) := by
  intro q
  obtain ⟨R,H,hh⟩ := exists_screens B q
  refine ⟨3*(2*H+1)^2,?_⟩
  filter_upwards [hh,eventually_gt_atTop 0] with N hN hn
  exact hw.windows hn hN

open Wiring.Sectors Rank.Projection Angles Observers CapMarks in
theorem ThinTraces.dim (ht : ThinTraces P) (h : Boards P B) (J : ℕ) (hj : 0 < J) (q : ℕ) :
    ∃ m, ∀ᶠ n in atTop, q*(lit (P n) J m).card ≤ (P n).card^2 := by
  refine ⟨4*(q*rate J)*toll (5024*J)+1,?_⟩
  filter_upwards [ht.subsets h (4*(q*rate J)^2)] with n hn
  exact lit_small (h.regular n) hj (Nat.lt_succ_self _) hn

theorem Weak.two_impossible (e : Weak h φ ν) (hl : SlowLines P D) (ht : ThinTraces P)
    (ho : ∀ R : ℕ → ℕ, Tendsto R atTop atTop → Subpower R (fun n => (P (φ n)).card) →
      TwoObserver.Supply (P ∘ φ) R) :
    ∀ᵐ x ∂(ν : Measure (State B)), ¬(¬(system B).Three x ∧ ¬OneSpeed x) := by
  by_contra hp
  obtain ⟨l,R,hr⟩ := hl.remote ht h
  obtain ⟨z,W,q,hw,hd⟩ := e.observations hl hp
  have hf := e.increasing.tendsto_atTop
  let E := fun n => crossings (sheet h (φ n)) z (W n)
  have hs := ho (R ∘ φ) (hr.grows.comp hf) (fun k => hf.eventually (hr.slow k))
  obtain ⟨ψ,X,Y,F,K,d,hψ,hK,_,hc⟩ := hs E q hd
  have hg := hψ.tendsto_atTop
  have hf' := hf.comp hg
  apply hc.impossible (l:=l ∘ φ ∘ ψ) hK (fun n => h.regular _) (h.size.comp hf')
    (fun n => hl.count _) (hr.grows.comp hf') (hr.deep.comp hf')
    (fun q => hf'.eventually (hr.rare q)) _ (hw.subseq hg).observed
  intro J hj q
  obtain ⟨m,hm⟩ := ht.dim h J hj q
  exact ⟨m,hf'.eventually hm⟩

end Drawing

end Directions.BandGap.Lift.Rank.Wild
