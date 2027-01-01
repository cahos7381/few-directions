/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedEdge

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Finite extension trees for either a short or a long initial spoke. -/

open IndexedSpokes.RatWindow

namespace MixCert


inductive Tree where
  | leaf (idx : ℕ)
  | fork (new : Plan) (nx : List (V × Tree)) (extra : Plan) (ex : List (V × Tree))

def level (m : List ℕ) (f : ℕ → ℕ → V) : Bool :=
  (List.range' 1 (m.length-1)).all fun i =>
    n m i == 1 && (f i 0).y == (f i 0).d

def verify (G : List Vertex) (short : Bool) : ℕ → List ℕ → (ℕ → ℕ → V) → Tree → Bool
  | 0, _, _, _ => false
  | _+1, r, f, .leaf idx =>
    if short then decide (24 ≤ r.sum) && enters G r f idx
    else decide (10 ≤ r.sum) && level r f
  | fuel+1, r, f, .fork new nx extra ex =>
    (if short then decide (r.sum < 24) else decide (r.sum < 7) || level r f) &&
    (check (grow r true) f false (nx.map Prod.fst) new &&
      nx.all (fun e => verify G short fuel (grow r true) (finish (grow r true) f e.1) e.2)) &&
    (check (grow r false) f false (ex.map Prod.fst) extra &&
      ex.all (fun e => verify G short fuel (grow r false) (finish (grow r false) f e.1) e.2))

def Weight (short : Bool) (m : List ℕ) : Prop :=
  if short then m.sum=24 else 7 ≤ m.sum ∧ m.sum ≤ 10

def Conclusion (G : List Vertex) (short : Bool) (m : List ℕ) (w : ℕ → ℕ → ℂ) : Prop :=
  if short then ∃ r z, State G (m.drop 1) (mixedShift w 1) r z
  else ∀ i, 0 < i → i < m.length → n m i=1 ∧ (w i 0).im=1
variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

variable {G : List Vertex} {r : List ℕ} {short : Bool} {fuel : ℕ} {T : Tree}

theorem level_sound (F : Fits m w f) (h : level m f = true) :
    ∀ i, 0 < i → i < m.length → n m i=1 ∧ (w i 0).im=1 := by
  intro i hi hj
  simp only [level,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨h₁,h₂⟩ := h i (List.mem_range'.mpr ⟨i-1,by omega,by omega⟩)
  have hh := F i 0 hj (by omega)
  refine ⟨h₁,?_⟩
  have he := hh.imag
  rw [h₂] at he
  apply mul_left_cancel₀ hh.nd
  rw [mul_one]
  exact he.symm

theorem tree_child (H : MixedWindow m w false) (F : Fits r w f)
    {fresh : Bool} (ha : Active (grow r fresh) m) {plan : Plan} {children : List (V × Tree)}
    (h : (check (grow r fresh) f false (children.map Prod.fst) plan &&
      children.all (fun e => verify G short fuel (grow r fresh)
        (finish (grow r fresh) f e.1) e.2)) = true) :
    ∃ p t, Fits (grow r fresh) w (finish (grow r fresh) f p) ∧
      verify G short fuel (grow r fresh) (finish (grow r fresh) f p) t = true := by
  rw [Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨p,hp,hf⟩ := check_sound (H.sub _ ha.toMixedPrefix) (grow_fit F fresh) h.1
  obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hp
  exact ⟨e.1,e.2,hf,h.2 e hm⟩

theorem verify_sound (H : MixedWindow m w false) (hw : Weight short m)
    (ha : Active r m) (F : Fits r w f) (hv : verify G short fuel r f T = true) :
    Conclusion G short m w := by
  induction fuel generalizing r f T with
  | zero => simp [verify] at hv
  | succ fuel ih =>
    cases T with
    | leaf idx =>
      cases short <;> simp only [verify,Weight,Conclusion,Bool.false_eq_true,ite_false,
        ite_true,Bool.and_eq_true,decide_eq_true_eq] at hv hw ⊢
      · obtain rfl := ha.finish H (hw.2.trans hv.1)
        exact level_sound F hv.2
      obtain rfl := ha.finish H (hw.le.trans hv.1)
      exact enters_sound H F hv.2
    | fork new nx extra ex =>
      rw [verify,Bool.and_eq_true,Bool.and_eq_true] at hv
      obtain ⟨⟨hc,hn⟩,he⟩ := hv
      by_cases hr : r=m
      · subst r
        cases short <;> simp only [Weight,Conclusion,Bool.false_eq_true,ite_false,
          ite_true,Bool.or_eq_true,decide_eq_true_eq] at hc hw ⊢
        · exact level_sound F (hc.resolve_left hw.1.not_gt)
        omega
      obtain ⟨fresh,hf⟩ := ha.extend H hr
      cases fresh with
      | true =>
        obtain ⟨p,t,h₁,h₂⟩ := tree_child H F hf hn
        exact ih hf h₁ h₂
      | false =>
        obtain ⟨p,t,h₁,h₂⟩ := tree_child H F hf he
        exact ih hf h₁ h₂

end MixCert

end Directions.Critical
