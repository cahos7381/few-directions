/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Rational.RatMixTest

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open IndexedSpokes.RatWindow

namespace MixCert.Catalog

/-! Every non-leaf proves the classification conditional on stopping here
and checks both ways of adding another point. -/

inductive Tree where
  | leaf (t : Test)
  | fork (t : Test) (new : MixCert.Plan) (nx : List (V × Tree))
      (extra : MixCert.Plan) (ex : List (V × Tree))

def verify (A : List Atlas.Spec) : ℕ → List ℕ → (ℕ → ℕ → V) → Tree → Bool
  | 0, _, _, _ => false
  | _+1, r, f, .leaf t => decide (24 ≤ r.sum) && pass A r f t
  | fuel+1, r, f, .fork t new nx extra ex =>
    pass A r f t &&
    (check (grow r true) f false (nx.map Prod.fst) new &&
      nx.all (fun e => verify A fuel (grow r true) (finish (grow r true) f e.1) e.2)) &&
    (check (grow r false) f false (ex.map Prod.fst) extra &&
      ex.all (fun e => verify A fuel (grow r false) (finish (grow r false) f e.1) e.2))

variable {m r : List ℕ} {w : Atlas.Chart} {f : ℕ → ℕ → V}
  {A : List Atlas.Spec} {fuel : ℕ} {T : Tree}

theorem tree_child (H : MixedWindow m w false) (F : Fits r w f)
    {fresh : Bool} (ha : Active (grow r fresh) m) {plan : MixCert.Plan} {children : List (V × Tree)}
    (h : (check (grow r fresh) f false (children.map Prod.fst) plan &&
      children.all (fun e => verify A fuel (grow r fresh)
        (finish (grow r fresh) f e.1) e.2)) = true) :
    ∃ p t, Fits (grow r fresh) w (finish (grow r fresh) f p) ∧
      verify A fuel (grow r fresh) (finish (grow r fresh) f p) t = true := by
  rw [Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨p,hp,hf⟩ := check_sound (H.sub _ ha.toMixedPrefix) (grow_fit F fresh) h.1
  obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hp
  exact ⟨e.1,e.2,hf,h.2 e hm⟩

theorem verify_sound (H : Atlas.Complete m w)
    (ha : Active r m) (F : Fits r w f) (hv : verify A fuel r f T = true) :
    Atlas.Listed A (Atlas.shape m w) := by
  induction fuel generalizing r f T with
  | zero => simp [verify] at hv
  | succ fuel ih =>
    cases T with
    | leaf t =>
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hv
      obtain rfl := ha.finish H.window (H.bound.trans hv.1)
      exact pass_sound H F hv.2
    | fork t new nx extra ex =>
      rw [verify,Bool.and_eq_true,Bool.and_eq_true] at hv
      obtain ⟨⟨hc,hn⟩,he⟩ := hv
      by_cases hr : r=m
      · subst r
        exact pass_sound H F hc
      obtain ⟨fresh,hf⟩ := ha.extend H.window hr
      cases fresh with
      | true =>
        obtain ⟨p,t,h₁,h₂⟩ := tree_child H.window F hf hn
        exact ih hf h₁ h₂
      | false =>
        obtain ⟨p,t,h₁,h₂⟩ := tree_child H.window F hf he
        exact ih hf h₁ h₂

end MixCert.Catalog

end Directions.Critical
