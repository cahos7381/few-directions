/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverInput
public import Frontier.Flows.WildReduction

/-!
# A common subpower horizon for the observer estimates

The threshold is chosen before the roots and hence can also be used in
the finite exceptional families evaluated on all the boards.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring Angles

variable {B : ℝ} {D : ℕ} {P : ℕ → Finset ℂ}

def admissible (Q : Finset ℂ) (k : ℕ) : Prop :=
  k^(k+1) < Q.card ∧ k * (alarms Q k).card ≤ Q.card^2

def stage (P : ℕ → Finset ℂ) (n : ℕ) : ℕ := Nat.findGreatest (admissible (P n)) n

def lower (P : ℕ → Finset ℂ) (n : ℕ) : ℕ := rootBound (stage P n) (P n).card

def horizon (P : ℕ → Finset ℂ) (n : ℕ) : ℕ := (lower P n + 1)^2

def alerts (P : ℕ → Finset ℂ) (n : ℕ) := alarms (P n) (stage P n)

theorem stage_admissible (h : Boards P B) (n : ℕ) : admissible (P n) (stage P n) := by
  apply Nat.findGreatest_spec (Nat.zero_le n)
  have hx := h.large n
  unfold admissible
  rw [zero_add,pow_one,zero_mul]
  exact ⟨by omega,Nat.zero_le _⟩

theorem stage_lower (h : Boards P B) (n : ℕ) : stage P n < lower P n := by
  by_contra! hle
  have ht : (P n).card ≤ lower P n ^ (stage P n + 1) :=
    Nat.find_spec (exists_root _ _)
  exact (stage_admissible h n).1.not_ge (ht.trans (Nat.pow_le_pow_left hle _))

theorem stage_grows (h : Boards P B) (hs : SlowLines P D) :
    Tendsto (stage P) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop k,h.size.eventually (eventually_gt_atTop (k^(k+1))),
    hs.rare h k k] with n hn h₁ h₂
  exact Nat.le_findGreatest hn (show admissible (P n) k from ⟨h₁,h₂⟩)

theorem lower_grows (h : Boards P B) (hs : SlowLines P D) :
    Tendsto (lower P) atTop atTop :=
  tendsto_atTop_mono (fun n => (stage_lower h n).le) (stage_grows h hs)

theorem alert_rare (h : Boards P B) (hs : SlowLines P D) :
    Rare P (fun _ => alerts P) := by
  intro _ q
  filter_upwards [(stage_grows h hs).eventually (eventually_ge_atTop q)] with n hn
  exact (Nat.mul_le_mul_right _ hn).trans (stage_admissible h n).2

theorem horizon_slow (h : Boards P B) (hs : SlowLines P D) :
    Subpower (horizon P) (fun n => (P n).card) := by
  let b := fun n => lower P n - 1
  have hn : Subpower b (fun n => (P n).card) := by
    intro k
    filter_upwards [(stage_grows h hs).eventually (eventually_ge_atTop k),
      (lower_grows h hs).eventually (eventually_ge_atTop 2)] with n hn ht
    have hb : 0 < b n := by unfold b; omega
    exact (Nat.pow_le_pow_right hb (show k ≤ stage P n + 1 by omega)).trans_lt
      (small_root (show b n < rootBound (stage P n) (P n).card by unfold b; unfold lower at *;omega))
  have he : Subpower (fun n => lower P n + 1) (fun n => (P n).card) :=
    subpower_shift h.size hn 2 (Eventually.of_forall (fun n => by unfold b;omega))
  intro k
  filter_upwards [he (2*k)] with n hn
  simpa only [horizon,←pow_mul] using hn

theorem witness_mono {Q : Finset ℂ} {L M R : ℕ} (h : L ≤ M) :
    witnesses Q L R ⊆ witnesses Q M R := by
  have co {t j} (hc : Close L t j) : Close M t j :=
    ⟨hc.1.trans (Nat.add_le_add_left h _),hc.2.trans (Nat.add_le_add_left h _)⟩
  have br {t x u y} (hb : Angles.Bracket Q L t x u y) : Angles.Bracket Q M t x u y := by
    obtain ⟨i,j,hi,hj,hh⟩ := hb
    exact ⟨i,j,⟨co hi.1,hi.2⟩,⟨co hj.1,hj.2⟩,hh⟩
  have ob {t x u y z} (ho : Angles.Observer Q L t x u y z) : Angles.Observer Q M t x u y z := by
    obtain ⟨a,b,c,d,e,f,g⟩ := ho
    exact ⟨a,b,c,d,co e,co f,br g⟩
  intro e he
  obtain ⟨he,u,hu,hn,hd,hr,hb,z,w,hz,hw,ht⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,u,hu,hn,hd,hr,br hb,z,w,ob hz,ob hw,ht⟩

variable {x : State B} {h : Boards P B} {p : ℕ → ℕ} {w : ℕ → Tail.Window}
  {z u : ℤ → ℝ} {g : ℕ → ℝ} {i k l a : ℤ}

structure Read (h : Boards P B) (x : State B) (p : ℕ → ℕ) (w : ℕ → Tail.Window)
    (z u : ℤ → ℝ) (g : ℕ → ℝ) : Prop extends RealRead x (sheet h ∘ p) w z u g where
  tends : Tendsto p atTop atTop
  depth : ∀ n, n ≤ stage P (p n)
  safe : ∀ n, w n ∉ excluded (P (p n)) n (alerts P (p n))

theorem Read.near (hd : Read h x p w z u g)
    (he : (system B).speed x i = (system B).speed x k)
    (hi : i ≠ k) (hs : (system B).Swap x a i l) :
    ∀ᶠ n in atTop, Doubles (P (p n)) (bead (sheet h ∘ p) w n i) (bead (sheet h ∘ p) w n k) →
      indexGap (sheet h ∘ p) w i k n ≤ lower P (p n) + a.natAbs := by
  filter_upwards [hd.witness he hi hs,hd.data.skipPairs (A:=alerts P ∘ p) hd.safe hs,
    hd.data.col_diff a 0] with n hw hn hc hx
  have ht : ¬ apart (lower P (p n)) (col (sheet h ∘ p) w n a) (cut (sheet h ∘ p) w n i k) :=
    fun ht => hn (witness_mono (Q:=P (p n)) (R:=lower P (p n)) (hd.depth n) (hw _ hx ht))
  unfold indexGap
  unfold apart at ht
  omega

theorem shift_cost (a : ℤ) (d i t r b c h : ℕ)
    (ht : (t:ℤ)-i = a-0) (hl : r+a.natAbs ≤ ((d:ℤ)-i).natAbs)
    (hh : ((d:ℤ)-i).natAbs ≤ b+a.natAbs+c)
    (hb : 2*a.natAbs+c+1 ≤ b) (h₁ : 2*b+1 ≤ h) :
    r ≤ (t-d)+(d-t)+1 ∧ (t-d)+(d-t)+1 ≤ h := by
  omega

theorem Read.control (hd : Read h x p w z u g) (hb : SlowLines P D)
    (he : (system B).speed x i = (system B).speed x k)
    (hi : i ≠ k) (hs : (system B).Swap x a i l) (r : ℕ) :
    ∀ᶠ n in atTop, let Q := bead (sheet h ∘ p) w n
      r ≤ Angles.length (P (p n)) (Q i,Q k) (Q l) ∧
        Angles.length (P (p n)) (Q i,Q k) (Q l) ≤ horizon P (p n) := by
  have ht := hd.model.regular.typical
  have hl : (system B).speed x k ≠ (system B).speed x l :=
    he ▸ ht.separates _ _ _ hs
  let b := (system B).contact x k l
  have hs' : (system B).Swap x b k l := ht.moves.contacts hl
  have hfar := hd.data.escapes hi (fun _ hs => ht.separates _ _ _ hs he)
  filter_upwards [hfar.eventually (eventually_ge_atTop (r+a.natAbs)),
    hd.near he hi hs,hd.near he.symm hi.symm hs',hd.data.ne hi,
    hd.data.cut_eq hs,hd.data.col_diff a 0,
    ((lower_grows h hb).comp hd.tends).eventually (eventually_ge_atTop (2*a.natAbs+b.natAbs+1))]
      with n hf h₁ h₂ hne hc hx hu
  have hk : indexGap (sheet h ∘ p) w i k n ≤ lower P (p n) + a.natAbs + b.natAbs := by
    rcases pair_scale (P (p n)) hne with hy|hy
    · exact (h₁ hy).trans (Nat.le_add_right _ _)
    have hh := h₂ hy
    rw [indexGap,cut,tick_symm] at hh
    change indexGap (sheet h ∘ p) w i k n ≤ lower P (p n) + b.natAbs at hh
    omega
  have hsq : 2 * lower P (p n) + 1 ≤ horizon P (p n) := by unfold horizon; nlinarith
  dsimp only [Function.comp_apply] at hu
  let S := sheet h ∘ p
  change r ≤ (cut S w n i l - cut S w n i k)+(cut S w n i k - cut S w n i l)+1 ∧
    (cut S w n i l - cut S w n i k)+(cut S w n i k - cut S w n i l)+1 ≤ horizon P (p n)
  change cut S w n i l = col S w n a at hc
  change (col S w n a:ℤ) - col S w n 0 = a-0 at hx
  change r + a.natAbs ≤ ((cut S w n i k:ℤ) - col S w n 0).natAbs at hf
  change ((cut S w n i k:ℤ) - col S w n 0).natAbs ≤ _ at hk
  rw [hc]
  exact shift_cost _ _ _ _ _ _ _ _ hx hf hk hu hsq

end Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated
