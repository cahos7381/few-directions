module

public import Directions.Conic.FormBarrier

/-!
# Algebraic data retained from a failure of polygon recognition
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


structure Model (A : Finset ℂ) (g c : ℂ) (p q : ℕ) : Prop where
  len : 3≤p
  short : 2≤q
  lower : q≤p
  upper : p≤q+1
  gen : ‖g‖=1
  other : ‖c‖=1
  runs : A=twinSet g c p q
  size : A.card=p+q
  bound : (products A).card+3≤2*(p+q)
  order : ∀ j, 0<j → j+2<2*(p+q) → ¬FitsOrder A j
  barrier : Barrier A g (c*g^(q-1)) (c*g^q)

theorem build_model (o : Rail P i M F) (hw : Alternating (F ∘ M) P.card s t)
    (hs : s≠0) (ht : t≠0)
    (hn : P.card=p+q) (hr : q≤p) (hl : p≤q+1)
    (hb : (lines P).card+3≤2*P.card) (hno : ¬FitsOrder P (lines P).card)
    (hB : Barrier (P.image F) (t/s) s t) :
    Model (P.image F) (t/s) (F (M (2*(q-1)+1))) p q := by
  have hp := o.big
  have hv : 2*(q-1)+1<P.card := by omega
  have ha : F (M (2*(q-1)+1))*(t/s)^(q-1)=s := hw.backward hv
  have hc : F (M (2*(q-1)+1))*(t/s)^q=t := by
    rw [show (t/s)^q=(t/s)^(q-1)*(t/s) from
      by rw [←pow_succ,Nat.sub_add_cancel (by omega)],←mul_assoc,ha,mul_div_cancel₀ _ hs]
  refine ⟨by omega,by omega,hr,hl,?_,o.unit _ (o.mem _ hv),o.split hw hs ht hn hr hl,
    by rw [card_image_of_injective _ F.injective,hn],?_,?_,by rwa [ha,hc]⟩
  · rw [←(hw.initial (by omega)).2]
    exact o.unit _ (o.mem _ (by omega))
  · rwa [prod_card,card_codes_affine,←card_lines,←hn]
  rintro j hj he ⟨G,hG⟩
  have hsub : P.image (F.trans G)⊆roots j := by rw [image_image] at hG;exact hG
  have hd := (dense_polygon hj (by omega) hsub).2.1
  exact hno ⟨F.trans G,by rwa [hd]⟩

theorem from_failure (hP : Regular P) (he : OnEllipse P) (hn : 5≤P.card)
    (hm : (lines P).card+vacancies P i<2*P.card)
    (hno : ¬FitsOrder P (lines P).card) :
    ∃ F : PlaneMap, ∃ g c, Model (P.image F) g c ((P.card+1)/2) (P.card/2) := by
  have hv := (jamison_neighbors_cases he hP.sep hm hno).1
  obtain ⟨M,F,o⟩ := rail hP he hn hv
  unfold vacancies at hv hm
  obtain ⟨a,ha⟩ := exists_at (P:=P) (i:=i) (by omega)
  obtain ⟨b,hb⟩ := exists_at (P:=P) (i:=i+1) (by omega)
  obtain ⟨h₁,h₂⟩ := barriers hP ha hb F
  rw [jump,Units.val_div_eq_div_val] at h₁ h₂
  rcases o.alternating ha hb with hw|hw
  · exact ⟨F,_,_,build_model o hw (label F a).ne_zero (label F b).ne_zero (by omega)
      (by omega) (by omega) (by omega) hno h₁⟩
  exact ⟨F,_,_,build_model o hw (label F b).ne_zero (label F a).ne_zero (by omega)
    (by omega) (by omega) (by omega) hno h₂⟩

end Turn.Shapes

end Directions
