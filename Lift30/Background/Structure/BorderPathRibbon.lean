module

public import Lift30.Background.Results.JamisonRootClassification

/-!
# The alternating path at the equality between coverage and the number of directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
structure Ribbon (A : Finset ℂ) (g c : ℂ) (p q : ℕ) : Prop where
  len : 3≤p
  short : 2≤q
  lower : q≤p
  upper : p≤q+1
  gen : ‖g‖=1
  other : ‖c‖=1
  runs : A=twinSet g c p q
  size : A.card=p+q
  bound : (products A).card+2=2*(p+q)
  order : ∀ j, 0<j → j+2≤2*(p+q) → ¬FitsOrder A j
  barrier : Barrier A g (c*g^(q-1)) (c*g^q)
  near : Near (products A) (c*g^(q-1)) (c*g^q)

theorem ribbon_of_rail (o : Rail P i M F) (hw : Alternating (F ∘ M) P.card s t)
    (hs : s≠0) (ht : t≠0)
    (hn : P.card=p+q) (hr : q≤p) (hl : p≤q+1)
    (hb : (lines P).card+2=2*P.card) (hno : ¬FitsOrder P (lines P).card)
    (hB : Barrier (P.image F) (t/s) s t)
    (hN : Near (products (P.image F)) s t) :
    Ribbon (P.image F) (t/s) (F (M (2*(q-1)+1))) p q := by
  have hp := o.big
  have hv : 2*(q-1)+1<P.card := by omega
  have ha : F (M (2*(q-1)+1))*(t/s)^(q-1)=s := hw.backward hv
  have hc : F (M (2*(q-1)+1))*(t/s)^q=t := by
    rw [show (t/s)^q=(t/s)^(q-1)*(t/s) from
      by rw [←pow_succ,Nat.sub_add_cancel (by omega)],←mul_assoc,ha,mul_div_cancel₀ _ hs]
  refine ⟨by omega,by omega,hr,hl,?_,o.unit _ (o.mem _ hv),o.split hw hs ht hn hr hl,
    by rw [card_image_of_injective _ F.injective,hn],?_,?_,by rwa [ha,hc],by rwa [ha,hc]⟩
  · rw [←(hw.initial (by omega)).2]
    exact o.unit _ (o.mem _ (by omega))
  · rwa [prod_card,card_codes_affine,←card_lines,←hn]
  rintro j hj he ⟨G,hG⟩
  have hsub : P.image (F.trans G)⊆roots j := by rw [image_image] at hG;exact hG
  have hf : FitsOrder P j := ⟨_,hsub⟩
  have := hf.count hj
  exact hno (by rwa [show (lines P).card=j by omega])

theorem extract_ribbon (hP : Regular P) (he : OnEllipse P) (hn : 5≤P.card)
    (hm : (lines P).card+2=2*P.card) (hv : vacancies P i=2)
    (hno : ¬FitsOrder P (lines P).card) :
    ∃ F : PlaneMap, ∃ g c, Ribbon (P.image F) g c ((P.card+1)/2) (P.card/2) := by
  obtain ⟨M,F,o⟩ := rail hP he hn hv
  unfold vacancies at hv
  obtain ⟨a,ha⟩ := exists_at (P:=P) (i:=i) (by omega)
  obtain ⟨b,hb⟩ := exists_at (P:=P) (i:=i+1) (by omega)
  obtain ⟨h₁,h₂⟩ := barriers hP ha hb F
  rw [jump,Units.val_div_eq_div_val] at h₁ h₂
  have hN : Near (products (P.image F)) (label F a) (label F b) :=
    ⟨fun h => (ha.less hb (by omega)).ne (label_inj F (Units.ext h)),face_label hP F ha hb⟩
  rcases o.alternating ha hb with hw|hw
  · exact ⟨F,_,_,ribbon_of_rail o hw (label F a).ne_zero (label F b).ne_zero (by omega)
      (by omega) (by omega) (by omega) hno h₁ hN⟩
  exact ⟨F,_,_,ribbon_of_rail o hw (label F b).ne_zero (label F a).ne_zero (by omega)
    (by omega) (by omega) (by omega) hno h₂
      (hN.reverse (prod_unit o.image_unit) (at_label hP o.image_unit ha) (at_label hP o.image_unit hb))⟩

end Turn.Margin

end Directions
