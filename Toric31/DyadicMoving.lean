/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Dyadic.DyadicFixed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Transfer

namespace Dyadic

open Fibres Levels Label
open scoped Topology
variable {d n k s : ℕ} {x : Fin (d+1) → ℂ}

variable {P : Plan d n}

variable {m : ℕ} {T : Finset Point}

def Sample (d s : ℕ) (T : Finset Point) :=
  Binary T ∧ T.card=s+1 ∧ (Free.heights T).card=d+1 ∧ Admissible T

theorem Plan.sample (P : Plan d n) (hn : 1≤n) (hm : 1≤m) :
    Sample d (n+1) (P.points (power_point m)) :=
  ⟨P.binary m,P.card (power_regular hm),P.level_count (power_regular hm),
    (P.binary m).active (P.nonflat (power_regular hm) hn)⟩

/-- A single fixed template at the maximum leading coefficient, and a sequence of
templates with every nonzero coordinate a nonnegative integral power of two.
For any fixed horizon their entire tables of attainable prices eventually agree. -/
theorem eventually_equal (hd : 1≤d) (hs : 2≤s) (hh : d≤s) :
    ∃ T : Finset Point, ∃ V : ℕ → Finset Point,
      T.card=s+1 ∧ (Free.heights T).card=d+1 ∧ Free.limitAt T d (s-1) ∧
      (∀ m, Sample d s (V m) ∧ Free.limitAt (V m) d 0) ∧
      ∀ K : ℕ, ∀ᶠ m in atTop, ∀ k ≤ K, ∀ b : Bool,
        attainable (V m) k b = attainable T k b := by
  obtain ⟨n,rfl⟩ : ∃ n,s=n+1 := ⟨s-1,by omega⟩
  obtain ⟨P⟩ := plans hd hh
  obtain ⟨x,hi,_,_⟩ := Examples.independent (d+1)
  refine ⟨P.points x,fun m => P.points (power_point (m+1)),P.card (regular hi),
    P.level_count (regular hi),P.limit hi (by omega),?_,?_⟩
  · exact fun m => ⟨P.sample (by omega) (Nat.succ_pos _),(P.binary _).fixed hd⟩
  exact fun K => (tendsto_add_atTop_nat 1).eventually (P.frozen hi K)

theorem moving (hd : 1≤d) (hs : 2≤s) (hh : d≤s) :
    ∃ V : ℕ → Finset Point, (∀ k, Sample d s (V k) ∧ Free.limitAt (V k) d 0) ∧
    ∀ mark : ℕ → Bool, Tendsto (fun k : ℕ => Free.value d k (leastExcess (V k) k (mark k)))
      atTop (𝓝 (Free.cost d (s-1))) := by
  obtain ⟨T,V,_,_,hl,hV,he⟩ := eventually_equal hd hs hh
  choose f hf using fun K => (he K).exists
  refine ⟨fun k => V (f k),fun k => hV _,fun mark => (hl mark).congr ?_⟩
  intro k
  have hh : leastExcess (V (f k)) k (mark k)=leastExcess T k (mark k) :=
    congrArg sInf (hf k k le_rfl _)
  exact congrArg (Free.value d k) hh.symm


end Dyadic

end Transfer

end ComplexGap

end Directions.Critical
