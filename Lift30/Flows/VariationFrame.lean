/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.Variation

/-!
# Propagation of convergence through a labelled frame
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Exact

open Topology
open _root_.Lift30 (MarkedFrame secTime ClockRigidity)
variable {α I J : Type*} {l : Filter α}
  {v u : I → ℝ} {t : J → ℝ} {E : I → I → J → Prop}
  {V A B : I → α → ℝ} {d : J → α → ℝ}
  {W : Set J} {P : Set I} {a b i j p q : I} {k m : J}

def particle (l : Filter α) (A B : I → α → ℝ) (i : I) : Prop :=
  Settles l (A i) ∧ Settles l (B i)

theorem ErrorSystem.incoming (h : ErrorSystem l v u t E V A B d)
    (he : E i j k) (hj : particle l A B j) (hk : Settles l (d k)) :
    Settles l (fun n => B i n - t k*A i n) := by
  have hv : Settles l (fun n => V i n - V j n) := ⟨_,(h.tend i).sub (h.tend j)⟩
  apply ((hj.2.sub ((fixed l (t k)).mul hj.1)).add (hv.mul hk)).congr
  filter_upwards [h.law _ _ _ he] with n hn
  linear_combination -hn

theorem ErrorSystem.outgoing (h : ErrorSystem l v u t E V A B d)
    (he : E i j k) (hne : i ≠ j) (hi : particle l A B i) (hj : particle l A B j) :
    Settles l (d k) := by
  have hv := (h.tend i).sub (h.tend j)
  have hn := sub_ne_zero.mpr (h.inj.ne hne)
  have he' := (hi.2.sub hj.2).sub ((fixed l (t k)).mul (hi.1.sub hj.1))
  apply (he'.div hv hn).congr
  filter_upwards [h.law _ _ _ he,hv.eventually_ne hn] with n h₁ h₂
  exact (div_eq_iff h₂).mpr (h₁.trans (mul_comm ..))

theorem ErrorSystem.secant (h : ErrorSystem l v u t E V A B d)
    (he : E i j k) (hne : i ≠ j) : secTime v u i j = t k :=
  (div_eq_iff (sub_ne_zero.mpr (h.inj.ne hne))).mpr (h.eq _ _ _ he)

theorem ErrorSystem.propagate (h : ErrorSystem l v u t E V A B d)
    (hd : ∀ k ∈ W, Settles l (d k)) (hf : MarkedFrame v u t E W P) :
    ∃ (X Y : I → α → ℝ) (p : I) (a : α → ℝ),
      X = shift v A p a ∧ Y = shift u B p a ∧
      ErrorSystem l v u t E V X Y d ∧ ∀ i ∈ P, particle l X Y i := by
  obtain ⟨H,⟨p,hp,q,hq,hpq⟩,hh,ht,hP⟩ := hf
  let s := amount v A p q
  let X := shift v A p s
  let Y := shift u B p s
  have h' : ErrorSystem l v u t E V X Y d := h.shifted p s
  have z₁ : X p = fun _ => 0 := shift_base .. 
  have z₂ : Y p = fun _ => 0 := shift_base ..
  have z₃ : X q = fun _ => 0 := shift_second h.inj A hpq
  have hp' : particle l X Y p := by rw [particle,z₁,z₂]; exact ⟨fixed ..,fixed ..⟩
  have hq' : particle l X Y q := by
    obtain ⟨k,hk,he⟩ := hh q hq p hp hpq.symm
    have hY := h'.incoming he hp' (hd _ hk)
    refine ⟨z₃.symm ▸ fixed _ _,hY.congr ?_⟩
    filter_upwards with n
    simp [z₃]
  have full (i) (hi : i ∈ H) : particle l X Y i := by
    by_cases hip : i = p
    · exact hip.symm ▸ hp'
    by_cases hiq : i = q
    · exact hiq.symm ▸ hq'
    obtain ⟨k,hk,hik⟩ := hh i hi p hp hip
    obtain ⟨m,hm,him⟩ := hh i hi q hq hiq
    have hn := ht i hi p hp q hq hip hiq hpq
    rw [h.secant hik hip,h.secant him hiq] at hn
    exact two_eqs hn (h'.incoming hik hp' (hd _ hk)) (h'.incoming him hq' (hd _ hm))
  refine ⟨X,Y,p,s,rfl,rfl,h',?_⟩
  intro r hr
  obtain ⟨i,hi,j,hj,k,hk,m,hm,hik,hjm,hn⟩ := hP r hr
  exact two_eqs hn (h'.incoming hik (full i hi) (hd _ hk))
    (h'.incoming hjm (full j hj) (hd _ hm))

end Directions.BandGap.Lift.Exact
