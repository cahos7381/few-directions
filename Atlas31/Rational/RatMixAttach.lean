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

/-! Reuse the previously checked extension tree when the first ray has two
points. Only the possible stops on the way to weight 24 need new tests. -/

inductive Marks where
  | node (t : Test) (left right : List Marks)

def attach (A : List Atlas.Spec) : ℕ → List ℕ → (ℕ → ℕ → V) → MixCert.Tree → Marks → Bool
  | 0, _, _, _, _ => false
  | _+1, r, f, .leaf _, .node t _ _ => pass A r f t
  | fuel+1, r, f, .fork _ nx _ ex, .node t left right =>
    pass A r f t &&
    (decide (nx.length ≤ left.length) && (nx.zip left).all (fun e =>
      attach A fuel (grow r true) (finish (grow r true) f e.1.1) e.1.2 e.2)) &&
    (decide (ex.length ≤ right.length) && (ex.zip right).all (fun e =>
      attach A fuel (grow r false) (finish (grow r false) f e.1.1) e.1.2 e.2))

variable {m r : List ℕ} {w : Atlas.Chart} {f : ℕ → ℕ → V}
  {A : List Atlas.Spec} {fuel : ℕ} {G : List Vertex} {T : MixCert.Tree} {M : Marks}

theorem attach_child (H : MixedWindow m w false) (F : Fits r w f)
    {fresh : Bool} (ha : Active (grow r fresh) m) {plan : MixCert.Plan}
    {cs : List (V × MixCert.Tree)} {ms : List Marks}
    (h : (check (grow r fresh) f false (cs.map Prod.fst) plan &&
      cs.all (fun e => MixCert.verify G true fuel (grow r fresh)
        (finish (grow r fresh) f e.1) e.2)) = true)
    (hm : (decide (cs.length ≤ ms.length) && (cs.zip ms).all (fun e =>
      attach A fuel (grow r fresh) (finish (grow r fresh) f e.1.1) e.1.2 e.2)) = true) :
    ∃ p t mark, Fits (grow r fresh) w (finish (grow r fresh) f p) ∧
      MixCert.verify G true fuel (grow r fresh) (finish (grow r fresh) f p) t = true ∧
      attach A fuel (grow r fresh) (finish (grow r fresh) f p) t mark = true := by
  rw [Bool.and_eq_true,List.all_eq_true] at h
  rw [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hm
  obtain ⟨p,hp,hf⟩ := check_sound (H.sub _ ha.toMixedPrefix) (grow_fit F fresh) h.1
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  have hh := h.2 e he
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp he
  have hj : i < (cs.zip ms).length := by
    rw [List.length_zip]
    exact lt_min hi (hi.trans_le hm.1)
  have hn := hm.2 _ (List.getElem_mem hj)
  rw [List.getElem_zip] at hn
  exact ⟨_,_,_,hf,hh,hn⟩

theorem attach_sound (H : Atlas.Complete m w) (ha : Active r m) (F : Fits r w f)
    (hv : MixCert.verify G true fuel r f T = true) (hm : attach A fuel r f T M = true) :
    Atlas.Listed A (Atlas.shape m w) := by
  induction fuel generalizing r f T M with
  | zero => simp [attach] at hm
  | succ fuel ih =>
    obtain ⟨t,left,right⟩ := M
    cases T with
    | leaf idx =>
      simp only [MixCert.verify,ite_true,Bool.and_eq_true,decide_eq_true_eq] at hv
      obtain rfl := ha.finish H.window (H.bound.trans hv.1)
      rw [attach] at hm
      exact pass_sound H F hm
    | fork new nx extra ex =>
      rw [MixCert.verify,Bool.and_eq_true,Bool.and_eq_true] at hv
      rw [attach,Bool.and_eq_true,Bool.and_eq_true] at hm
      by_cases hr : r=m
      · subst r
        exact pass_sound H F hm.1.1
      obtain ⟨fresh,hf⟩ := ha.extend H.window hr
      cases fresh with
      | true =>
        obtain ⟨p,t,a,h₁,h₂,h₃⟩ := attach_child H.window F hf hv.1.2 hm.1.2
        exact ih hf h₁ h₂ h₃
      | false =>
        obtain ⟨p,t,a,h₁,h₂,h₃⟩ := attach_child H.window F hf hv.2 hm.2
        exact ih hf h₁ h₂ h₃

end MixCert.Catalog

end Directions.Critical
