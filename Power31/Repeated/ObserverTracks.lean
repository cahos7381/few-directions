/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Repeated.ObserverPrize

/-!
# Visible observations in a fixed window
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated

open MeasureTheory Topology Function Average
open Wild.Paths Projection.Raw Wiring Angles Angles.Repeated

variable {B : ℝ} {P : ℕ → Finset ℂ} {h : Boards P B} {x : State B}
  {p : ℕ → ℕ} {w : ℕ → Tail.Window} {z u : ℤ → ℝ} {g : ℕ → ℝ}
  {S : ℕ → Sheet B} {i k l j d : ℤ}
  {D L N T H K C a R m q I b : ℕ} {A : ℝ}

def Supported (x : State B) (A : ℝ) (L : ℕ) (i l : ℤ) : Prop :=
  ∀ (S : ℕ → Sheet B) (w : ℕ → Tail.Window), Reads x S w →
    ∀ᶠ n in atTop, TwoSided (S n).points A L (bead S w n i,bead S w n l)

def whenAt (x : State B) (e : ℤ × ℤ) := (system B).contact x e.1 e.2

def whereAt (x : State B) (e : ℤ × ℤ) :=
  (system B).rank x (whenAt x e) e.1

structure Tracked (x : State B) (A : ℝ) (L a N T : ℕ) (d : ℤ) (e : ℤ × ℤ) : Prop where
  event : e ∈ (system B).events x L N T
  beacon : (system B).Beacon x a (whenAt x e) e.1 e.2
  time : 0 ≤ whenAt x e ∧ whenAt x e < T
  place : 0 ≤ whereAt x e ∧ whereAt x e < T
  target : (system B).rank x (whenAt x e) e.2 = whereAt x e + d
  support : Supported x A L e.1 e.2

def tracks (x : State B) (A : ℝ) (L a N T : ℕ) (d : ℤ) :=
  ((system B).events x L N T).filter (Tracked x A L a N T d)

theorem mem_tracks {e : ℤ × ℤ} :
    e ∈ tracks x A L a N T d ↔ Tracked x A L a N T d e :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.event,h⟩⟩

theorem Tracked.first {e : ℤ × ℤ} (he : Tracked x A L a N T d e) :
    e.1 ∈ Tail.axis N := (mem_product.mp (mem_filter.mp he.event).1).1

theorem Tracked.second {e : ℤ × ℤ} (he : Tracked x A L a N T d e) :
    e.2 ∈ Tail.axis N := (mem_product.mp (mem_filter.mp he.event).1).2

theorem Tracked.unique {e f : ℤ × ℤ} (he : Tracked x A L a N T d e)
    (hf : Tracked x A L a N T d f) (ht : whenAt x e = whenAt x f)
    (hr : whereAt x e = whereAt x f) : e = f := by
  have hy := he.target
  rw [ht,hr,←hf.target] at hy
  unfold whereAt at hr
  rw [ht] at hr
  exact Prod.ext (((system B).bij x _).1 hr) (((system B).bij x _).1 hy)

def Covers (x : State B) (N T H I : ℕ) : Prop :=
  0 < I ∧ N ≤ I ∧ T ≤ I ∧ H ≤ I ∧
    ∀ i ∈ Tail.axis N, ∀ l ∈ Tail.axis N, ∀ k ∈ Tail.axis N,
      ((system B).rank x (whenAt x (i,l)) k -
        (system B).rank x (whenAt x (i,l)) i).natAbs ≤ I

theorem covers_exists (x : State B) (N T H : ℕ) : ∃ I, Covers x N T H I := by
  let f := fun p : ℤ × ℤ × ℤ =>
    ((system B).rank x (whenAt x (p.1,p.2.1)) p.2.2 -
      (system B).rank x (whenAt x (p.1,p.2.1)) p.1).natAbs
  let U := Tail.axis N ×ˢ Tail.axis N ×ˢ Tail.axis N
  refine ⟨N+T+H+1+U.sup f,by omega,by omega,by omega,by omega,?_⟩
  intro i hi l hl k hk
  exact (le_sup (f:=f) (show (i,l,k) ∈ U from mem_product.mpr
    ⟨hi,mem_product.mpr ⟨hl,hk⟩⟩)).trans (Nat.le_add_left _ _)

theorem Trial.checked (hd : Trial h x L a R m q I b A p w z u g)
    (hs : SlowLines P D) (hc : Covers x N T H I) (ha : 0 < a)
    (he : Tracked x A L a N T d (i,l)) (hk : k ∈ Tail.axis N)
    (hv : (system B).speed x k = (system B).speed x i) :
    ∀ᶠ n in atTop, let Q := bead (sheet h ∘ p) w n
      Checked P (p n) a I b (Q i) (Q l) (Q k) := by
  have h₁ := hd.data.mem k
  by_cases hn : i = k
  · subst k
    filter_upwards [h₁] with n h₁
    exact ⟨h₁,fun h => (h rfl).elim⟩
  have hr := hc.2.2.2.2 i he.first l he.second k hk
  have hy := marked hd.toRealRead he.beacon ha hc.1 (by decide : 0 < 1)
    hv.symm hn (by simpa only [mul_one] using hr)
  filter_upwards [h₁,hy,hd.control hs hv.symm hn he.beacon.crosses b] with n h₁ hy hh
  exact ⟨h₁,fun _ => ⟨hh.1,hh.2,hy⟩⟩

theorem Trial.forced (hd : Trial h x L a R m q I b A p w z u g)
    (hs : SlowLines P D) (hc : Covers x N T H I) (ha : 0 < a)
    (he : Tracked x A L a N T d (i,l)) (K C J : ℕ) :
    ∀ᶠ n in atTop, let Q := bead (sheet h ∘ p) w n
      (system B).Matched x Q L N T H K C J i l →
        (system B).LongLine x Q N J i := by
  have ht : (whenAt x (i,l)).natAbs ≤ I := by
    have := he.time
    have := hc.2.2.1
    omega
  have hi : i.natAbs ≤ I := by
    have hv : i ∈ Tail.axis N := he.first
    have := mem_Icc.mp hv
    have := hc.2.1
    omega
  have hv := he.beacon.crosses
  have hcheck := (eventually_all_finset ((system B).peers x i N)).mpr
    (fun k hk => hd.checked hs hc ha he (mem_filter.mp hk).1 (mem_filter.mp hk).2)
  filter_upwards [hd.skip hv ht hi,hcheck,he.support _ _ hd.data,hd.data.mem i,hd.data.mem l,
    hd.data.ne hv.ne] with n hn hcheck hp hi hl hne
  dsimp only
  intro hmatch
  rcases hmatch with h|h'
  · exact h.1
  exfalso
  apply hn
  apply packet_charge h' hc.2.2.2.1 (mem_offDiag.mpr ⟨hi,hl,hne⟩) hp
  intro v w' hw'
  obtain ⟨e,he',hpair⟩ := mem_image.mp hw'
  obtain ⟨he',hvel,_⟩ := mem_filter.mp he'
  have he₁ := (mem_product.mp (mem_filter.mp he').1).1
  have hv' := hcheck e.1 (mem_filter.mpr ⟨he₁,hvel⟩)
  have h₁ := congrArg Prod.fst hpair
  change bead (sheet h ∘ p) w n e.1 = v at h₁
  subst v
  exact hv'

end Directions.BandGap.Lift.Rank.Wild.Drawing.Repeated
