/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Singleton.CertSingleInit
public import Atlas31.Singleton.SingleMiniInput

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Cert.Single.Mini

open IndexedSpokes

/-! The existing symbolic extension certificates only need the constraints up
to the next spoke. A smaller window adds a second possibility, stopping at the
present prefix. The list e allows extra exceptional parameters at a stop. -/

variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ} {f : ℕ → V} {i m n : ℕ}
  {x : ℂ} {aa : Bool}
variable {b : Mode} {e exc : List ℤ} {P Q : Prefix}

theorem targets_complete (H : C.SingleMini l w) (h : Fits w t f m)
    (hl : 4 ≤ m) (hm : m < C.s) (ha : aa = true → C.AllA)
    (hn : turn (w 0) (w 1) (w 2) ≠ 0) :
    ∃ a ∈ targets f m aa, a.At t (w m) := by
  obtain ⟨j,hj,hj',u,hu,v,hv,hd,he⟩ := H.extend m aa hl hm ha hn
  obtain ⟨r,hr,hr'⟩ := lead_complete h hl hu
  obtain ⟨s,hs,hs'⟩ := lines_complete h (show j < m by omega) hv
  rw [he]
  refine ⟨_,?_,(h (m-2) (by omega)).intersect (h j (by omega)) hr' hs' hd⟩
  exact List.mem_flatMap.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,
      bne_iff_ne.mpr hj'⟩,List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨s,hs,rfl⟩⟩⟩

theorem data_holds (H : C.SingleMini l w) (h : Fits w t f (m+1))
    (hm : m < C.s) (he : ∀ k ∈ exc, t ≠ (k:ℝ)) : (data f m exc).Holds t := by
  constructor
  · intro a ha
    obtain ⟨j,hj,hf⟩ := List.mem_flatMap.mp ha
    have hj' := List.mem_range'.mp hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact (h j (by omega)).yPos (H.height _ (by omega) (by omega))
    exact (h (j-1) (by omega)).detPos (h j (by omega)) (H.order _ _ (by omega) (by omega))
  · intro a ha
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
    exact ⟨_,(Poly.atX t).sub (Poly.atInt t k),sub_ne_zero.mpr (he k hk)⟩
  intro L hL
  obtain ⟨j,hj,hr⟩ := List.mem_flatMap.mp hL
  have hj' := List.mem_range'.mp hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have hi' := List.mem_range.mp hi
  obtain ⟨v,hv,he⟩ := H.sums i j (by omega) (by omega)
  obtain ⟨u,hu,hu'⟩ := sums_complete h (by omega : j < m+1) hv
  exact ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,
    ((h i (by omega)).add (h j (by omega))).detEq hu' he⟩

theorem no_four (H : C.SingleMini l w) (h : Fits w t f (m+1))
    (hl : 4 ≤ m) (hm : m < C.s) (hc : four f m = true) : False := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
  have h1 := (h (m-3) (by omega)).zeroArea (h (m-2) (by omega)) (h (m-1) (by omega)) ha
  have h2 := (h (m-2) (by omega)).zeroArea (h (m-1) (by omega)) (h m (by omega)) hb
  apply H.no_four (m-3) (by omega)
  rw [show m-3+1=m-2 by omega,show m-3+2=m-1 by omega,show m-3+3=m by omega]
  exact ⟨h1,h2⟩

structure Scenario (b : Mode) (e : List ℤ) (C : IndexedSpokes) (l : ℤ) (w : ℕ → ℂ) (t : ℝ) : Prop where
  window : C.SingleMini l w
  pos : 0 < t
  exc : ∀ k ∈ b.exc ++ e, t ≠ (k:ℝ)
  mode : b.aa = true → C.AllA
  ne : turn (w 0) (w 1) (w 2) ≠ 0

theorem step (H : Scenario b e C l w t) (h : Fits w t (atIndex P) P.length)
    (hl : 4 ≤ P.length) (hm : P.length < C.s) {L : List Action}
    (hc : check b P Q L = true) :
    ∃ u ∈ Q, Fits w t (atIndex (P++[u])) (P++[u]).length := by
  obtain ⟨a,ha,hz⟩ := targets_complete H.window h hl hm H.mode H.ne
  obtain ⟨c,he⟩ := pairCheck_get (f:=verify b P Q) (r:=L) hc ha
  cases c with
  | parallel =>
    obtain ⟨d,hd,hn⟩ := hz.denom
    exact False.elim (hn (hd.vanish he))
  | line => exact False.elim (no_four H.window (extend h hz) hl hm he)
  | stop c =>
    exact False.elim (Problem.refute (data_holds H.window (extend h hz) hm (fun k hk => H.exc k (List.mem_append_left _ hk))) H.pos c he)
  | go i q =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq,atIndex] at he
    obtain ⟨hi,hv⟩ := he
    rw [List.getElem?_eq_getElem hi] at hv
    exact ⟨Q[i],List.getElem_mem hi,extendLit h (hz.reduce _ q hv)⟩

def Closed (b : Mode) (e : List ℤ) (P : Prefix) : Prop :=
  ∀ {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ}, Scenario b e C l w t →
    Fits w t (atIndex P) P.length → C.s = P.length → Atlas.Listed Atlas.singles (miniShape C.s w)

def Checked (b : Mode) (e : List ℤ) (P : Prefix) : Prop :=
  ∀ {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {t : ℝ}, Scenario b e C l w t →
    Fits w t (atIndex P) P.length → P.length ≤ C.s → Atlas.Listed Atlas.singles (miniShape C.s w)

def Branches (b : Mode) (e : List ℤ) (P Q : Prefix) := ∀ u ∈ Q, Checked b e (P++[u])

theorem nil (b : Mode) (e : List ℤ) (P : Prefix) : Branches b e P [] := by
  intro u hu
  simp at hu

theorem cons {a : V.Lit} (h : Checked b e (P++[a])) (k : Branches b e P Q) :
    Branches b e P (a::Q) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|he
  · exact h
  exact k u he

theorem certify (b : Mode) (e : List ℤ) (P Q : Prefix) (L : List Action)
    (hl : 4 ≤ P.length) (hc : check b P Q L = true)
    (hs : Closed b e P) (h : Branches b e P Q) : Checked b e P := by
  intro C l w t H hf hn
  rcases hn.eq_or_lt with hm|hm
  · exact hs H hf hm.symm
  obtain ⟨u,hu,hw⟩ := step H hf hl hm hc
  exact h u hu H hw (by simp;omega)

end Cert.Single.Mini

end Directions.Critical
