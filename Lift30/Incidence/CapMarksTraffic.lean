/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapMarksSurvey

/-!
The traffic argument of Directions.LoomTraffic, with the repeated-pair
bound restricted to loci in individual general position.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions.BandGap.Lift.CapMarks

open Wiring hiding Bar bars part_bar
open Wiring.Sectors
open Wiring.Sectors.Tint (Bar bars part_bar)
open Wiring.Sectors.Tint.Survey (bars_large)

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep Sweep.Equation
variable {U : Finset (Finset ℂ)} {f : Branch} {b₁ : Bool}
  {e₁ e₂ e₃ : ℂ × ℂ} {R T L κ : ℕ}

variable {v₀ v₁ : Bar} {D : Finset Bar}

namespace Survey
variable (σ : Survey P U κ)

def cost (v : Bar) := σ.ties v + σ.change v

def keep (K : ℕ) := (bars P U κ).filter fun v => σ.cost v ≤ K

theorem good (hv : v₀∈σ.keep K) :
    v₀∈bars P U κ ∧ σ.ties v₀ + σ.change v₀≤K := mem_filter.mp hv

theorem cost_le (h : ∀ X∈U,u≤(picked P X κ).card) (ht : 0<T) (hw : U.card≤T*u) :
    (∑ v∈bars P U κ,σ.cost v)≤641*T*(bars P U κ).card := by
  simp only [cost,sum_add_distrib]
  have h₁ := Nat.mul_le_mul_left U.card hw
  have h₂ := Nat.mul_le_mul_left T (bars_large h)
  have h₃ := Nat.mul_le_mul_right (bars P U κ).card ht
  linarith only [σ.total_ties,σ.total_change,h₁,h₂,h₃]

theorem keep_large (h : ∀ X∈U,u≤(picked P X κ).card) (ht : 0<T) (hw : U.card≤T*u) :
    U.card*u ≤ 8*(σ.keep (1282*T)).card := by
  let D := (bars P U κ).filter fun v => ¬σ.cost v ≤ 1282*T
  have hu : 1282*T*D.card≤641*T*(bars P U κ).card := by
    apply le_trans _ (σ.cost_le h ht hw)
    apply le_trans _ (sum_le_sum_of_subset (show D⊆bars P U κ from filter_subset ..))
    rw [mul_comm,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun v hv => (lt_of_not_ge (mem_filter.mp hv).2).le
  have hd : 2*D.card≤(bars P U κ).card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<641*T by positivity)
    linarith only [hu]
  have he : (σ.keep (1282*T)).card + D.card = (bars P U κ).card :=
    card_filter_add_card_filter_not (fun v => σ.cost v ≤ 1282*T)
  have hx := bars_large h
  omega

end Survey

namespace Survey
variable (σ : Survey P U κ)

def rankAt (i : ℕ) := σ.table.below i (σ.table.y i)

def near (K i : ℕ) :=
  (range P.card).filter fun j => Sweep.gap (σ.rankAt i) (σ.rankAt j) ≤ K

def stretch (K i j : ℕ) := (σ.near K i).filter fun k => i<k ∧ k≤j

def traffic (K : ℕ) (v : Bar) := σ.stretch K (σ.src v) (σ.dst v)

theorem distance (hv : v₀∈σ.keep K) : σ.dst v₀∈σ.near K (σ.src v₀) := by
  obtain ⟨hs,hc⟩ := σ.good hv
  have hi := σ.columns hs
  have ha := σ.motion_at (σ.table.low v₀.1) v₀ hi.1.le le_rfl
  have hm : σ.motion (σ.table.low v₀.1) v₀.2 ≤ K := by unfold change at hc;omega
  replace ha := ha.trans hm
  rw [Frame.low,Frame.low,(σ.both hs).1,(σ.both hs).2] at ha
  exact mem_filter.mpr ⟨mem_range.mpr hi.2,ha⟩

theorem narrow (hv : v₀∈σ.keep K) (ht : i∈σ.traffic K v₀) :
    σ.rankAt i ≤ σ.table.low v₀.1 i + 2*K ∧
    σ.table.high v₀.1 i ≤ σ.rankAt i + 2*K := by
  obtain ⟨hs,hc⟩ := σ.good hv
  obtain ⟨hn,h,h'⟩ := mem_filter.mp ht
  have he := (mem_filter.mp hn).2
  have hl := σ.motion_at (σ.table.low v₀.1) v₀ h.le h'
  have hu := σ.motion_at (σ.table.high v₀.1) v₀ h.le h'
  have hh := σ.table.balance (σ.src v₀)
  have hy := (σ.both hs).1
  have h₁ : σ.table.low v₀.1 (σ.src v₀) = σ.rankAt (σ.src v₀) := by
    rw [Frame.low,hy];rfl
  have h₂ : σ.table.high v₀.1 (σ.src v₀) = σ.rankAt (σ.src v₀)+σ.ties v₀ := by
    rw [Frame.high,hy,Frame.atMost,←hh,Nat.add_sub_cancel];rfl
  rw [h₁] at hl
  rw [h₂] at hu
  unfold change at hc
  unfold Sweep.gap at he hl hu
  omega

end Survey

namespace Survey
variable (σ : Survey P U κ)

theorem column_bound (hk : 0<K) (i : ℕ) :
    ((σ.keep K).filter fun v => i∈σ.traffic K v).card ≤ 8*K := by
  let D := (σ.keep K).filter fun v => i∈σ.traffic K v
  let F := D.image Sigma.fst
  have he (v) (hv : v∈D) := (σ.good (mem_filter.mp hv).1).1
  have hp (v) (hv : v∈D) : i-1∈σ.interval v.2 := by
    have hl : σ.src v < i ∧ i≤σ.dst v := (mem_filter.mp (mem_filter.mp hv).2).2
    rw [interval,mem_Ico]
    unfold src dst at hl
    omega
  have hin : Set.InjOn (fun v : Bar => v.1) ↑D := by
    intro v hv w hw hh
    exact σ.one (he v hv) (he w hw) (hp v hv) (hp w hw) hh
  have hu : F⊆U := image_subset_iff.mpr fun v hv => (part_bar (he _ hv)).1
  let L := 2*K
  let b := σ.rankAt i / L
  have hl : b*L≤σ.rankAt i := Nat.div_mul_le_self ..
  have hh : σ.rankAt i < b*L+L := Nat.lt_div_mul_add (by unfold L;positivity)
  have hf : F.card≤4*L := by
    have ha (a) (ha : a∈F) :
        b*L≤σ.table.low a i+L ∧ σ.table.high a i≤b*L+3*L := by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      obtain ⟨hv,hi⟩ := mem_filter.mp hv
      have := σ.narrow hv hi
      unfold L at *
      omega
    simpa [table] using σ.table.between hu (fun a h => (ha a h).1) (fun a h => (ha a h).2)
  unfold F at hf
  rw [card_image_of_injOn hin] at hf
  exact hf.trans_eq (by unfold L;ring)

theorem traffic_sum (hk : 0<K) :
    (∑ v∈σ.keep K, (σ.traffic K v).card) ≤ P.card*(8*K) := by
  have he (v) (_ : v∈σ.keep K) :
      (σ.traffic K v).card=∑ i∈range P.card,if i∈σ.traffic K v then 1 else 0 := by
    rw [←card_filter]
    congr 1
    ext i
    exact ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,h⟩,fun h => (mem_filter.mp h).2⟩
  rw [sum_congr rfl he,sum_comm]
  simpa only [card_filter,sum_const,smul_eq_mul,card_range] using
    sum_le_sum (s:=range P.card) fun i _ => σ.column_bound hk i

end Survey

namespace Survey
variable (σ : Survey P U κ)

def close (K L i : ℕ) :=
  (σ.near K i).filter fun j => i<j ∧ (σ.stretch K i j).card<L

def closePairs (K L : ℕ) := (range P.card).biUnion fun i =>
  (σ.close K L i).image fun j => (i,j)

theorem few_targets (K L i : ℕ) : (σ.close K L i).card≤L := by
  let A := σ.close K L i
  rcases A.eq_empty_or_nonempty with hh|hh
  · change A.card≤L
    simp [hh]
  have hk := max'_mem A hh
  have ha := (mem_filter.mp hk).2.2
  apply le_trans _ ha.le
  apply card_le_card
  intro j hj
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1,le_max' A j hj⟩

theorem pairs_bound (K L : ℕ) : (σ.closePairs K L).card ≤ P.card*L := by
  apply card_biUnion_le.trans
  rw [←card_range P.card,←smul_eq_mul,←sum_const,card_range]
  apply sum_le_sum
  intro i _
  exact card_image_le.trans (σ.few_targets K L i)

def pair (v : Bar) := (σ.src v,σ.dst v)

theorem repeated (hD : D⊆bars P U κ) (z : ℕ × ℕ) :
    (D.filter fun v => σ.pair v=z).card≤12 := by
  let e := (σ.G.read z.1,σ.G.read z.2)
  have he (v) (hv : v∈D.filter fun v => σ.pair v=z) : v.2=e := by
    obtain ⟨hv,hh⟩ := mem_filter.mp hv
    obtain ⟨h₀,h₁⟩ := σ.member (hD hv)
    unfold e
    rw [←hh]
    change v.2=(σ.G.read (σ.G.col v.2.1),σ.G.read (σ.G.col v.2.2))
    rw [σ.G.right _ h₀,σ.G.right _ h₁]
  apply le_trans _ (picked_repeats (P:=P) U σ.gen e κ)
  apply card_le_card_of_injOn Sigma.fst
  · intro v hv
    rw [←he v hv]
    exact mem_filter.mpr (part_bar (hD (mem_filter.mp hv).1))
  intro v hv w hw hh
  exact Sigma.ext hh (heq_of_eq ((he _ hv).trans (he _ hw).symm))

end Survey

namespace Survey
variable (σ : Survey P U κ)

def short (K L : ℕ) := (σ.keep K).filter fun v => (σ.traffic K v).card<L

theorem short_le (K L : ℕ) : (σ.short K L).card ≤ P.card*L*12 := by
  have hf : Set.MapsTo σ.pair ↑(σ.short K L) ↑(σ.closePairs K L) := by
    intro v hv
    obtain ⟨hv,hk⟩ := mem_filter.mp hv
    have hs := σ.columns (σ.good hv).1
    exact mem_biUnion.mpr ⟨σ.src v,mem_range.mpr (hs.1.trans hs.2),
      mem_image.mpr ⟨σ.dst v,mem_filter.mpr ⟨σ.distance hv,hs.1,hk⟩,rfl⟩⟩
  have hh (z) (_ : z∈σ.closePairs K L) :
      ((σ.short K L).filter fun v => σ.pair v=z).card ≤ 12 :=
    σ.repeated (fun _ hv => (σ.good (mem_filter.mp hv).1).1) z
  rw [card_eq_sum_card_fiberwise hf]
  apply (sum_le_sum hh).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (σ.pairs_bound ..)

theorem dichotomy (hk : 0<K) (L : ℕ) :
    L*(σ.keep K).card ≤ L*(P.card*L*12) + P.card*(8*K) := by
  let D := (σ.keep K).filter fun v => ¬ (σ.traffic K v).card < L
  have h : L*D.card ≤ P.card*(8*K) := by
    apply le_trans _ (σ.traffic_sum hk)
    apply le_trans _ (sum_le_sum_of_subset (show D⊆σ.keep K from filter_subset ..))
    rw [mul_comm,←smul_eq_mul,←sum_const]
    exact sum_le_sum fun _ hv => le_of_not_gt (mem_filter.mp hv).2
  have he : (σ.short K L).card + D.card=(σ.keep K).card :=
    card_filter_add_card_filter_not _
  rw [←he,mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (σ.short_le K L)) h

include σ

theorem bound (h : ∀ X∈U,u≤(picked P X κ).card) (ht : 0<T) (hw : U.card≤T^2*u) :
    U.card*u≤5615*P.card*T := by
  have he := σ.keep_large h (show 0<T^2 by positivity) hw
  have hl := σ.dichotomy (show 0<1282*T^2 by positivity) (30*T)
  apply Nat.le_of_mul_le_mul_left _ ht
  linarith only [Nat.mul_le_mul_left T he,hl,Nat.zero_le (P.card*T^2)]

end Survey

theorem counted (hP : Set.InjOn re ↑P) (hu : 0<u) (ht : u^2≤36*P.card)
    (hf : ∀ X∈U, Full P X) (hg : ∀ X∈U, General X) (h : ∀ X∈U,u≤(picked P X κ).card) :
    U.card*u^3≤127000000*P.card^2 := by
  obtain ⟨G⟩ := board hP
  let σ : Survey P U κ := ⟨hP,G,hf,hg⟩
  by_cases hw : U.card≤u
  · have hh := σ.bound h (by decide : 0<1) (by simpa)
    have he := Nat.mul_le_mul hh ht
    linarith only [he,Nat.zero_le (P.card^2)]
  let J := Nat.sqrt (U.card/u)
  have h₁ : J^2*u≤U.card :=
    (Nat.mul_le_mul_right _ (Nat.sqrt_le' _)).trans (Nat.div_mul_le_self _ _)
  have h₂ : U.card<(J+1)^2*u := by
    exact (Nat.div_lt_iff_lt_mul hu).mp (Nat.lt_succ_sqrt' _)
  have hj : 0<J := by
    by_contra! hn
    rw [show J=0 by omega] at h₂
    norm_num at h₂
    omega
  have hl := Nat.mul_le_mul_right u (Nat.pow_le_pow_left (show J+1≤2*J by omega) 2)
  have h₃ : (J+1)^2*u≤4*U.card := by linarith only [hl,h₁]
  have hh := σ.bound h (by omega : 0<J+1) h₂.le
  apply Nat.le_of_mul_le_mul_left _ (show 0<U.card by omega)
  have he := (Nat.mul_le_mul_right u (Nat.pow_le_pow_left hh 2))
  linarith only [he,Nat.mul_le_mul_left (P.card^2) h₃,Nat.zero_le (P.card^2*U.card)]

end Directions.BandGap.Lift.CapMarks

