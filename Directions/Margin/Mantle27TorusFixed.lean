module

public import Directions.Margin.Mantle27TorusTwin

/-!
# Transport with a fixed double root
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

namespace Frame

variable {A : Frame} {G : Probe} {S : Finset (ℂ × ℂ)} {x y : ℂ}

theorem anchored (hr : A.r = 0) (hp : A.R = twin)
    (hn : ¬ A.F.Splits) (he : ∀ p ∈ S, A.F.Holds p.1 p.2)
    (hx : ∀ p ∈ S, p.1 ≠ 0) (hy : ∀ p ∈ S, p.2 ≠ 0)
    (hs : Free S Prod.fst Prod.snd A.F.Holds) :
    Anchor.Steps S A.F := by
  intro h e v hh hc hv sc
  have h₀ : A.R.eval 0 ≠ 0 := by rw [hp];exact twin_zero_ne
  have hdeg : A.R.natDegree = 2 := by rw [hp,twin_degree]
  have hprice : A.price = 8 := by rw [price,hdeg]
  let B := A.base.scale A.r 1 v⁻¹
  have hb : B.U.eval 0 ≠ 0 := by
    unfold B
    rw [Probe.scaled_zero]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ one_ne_zero)
      (pow_ne_zero _ (inv_ne_zero hv))) (base_zero h₀)
  have hvb : B.Valid A.R.natDegree := Probe.scale_valid _ (base_valid h₀) (base_zero h₀)
    one_ne_zero (inv_ne_zero hv)
  obtain ⟨f,hf,ht⟩ := transport hh hc hb
  let G := B.move f
  have hg : G.U.eval 0 ≠ 0 := by
    simp only [G,Probe.move,Probe.moved_zero,hf,ne_eq,one_ne_zero,not_false_eq_true]
  have hvg : G.Valid A.R.natDegree := Probe.move_valid hvb (hf.trans_ne one_ne_zero)
  have hu : G.U = C (f ((v⁻¹)^2*A.F.d))*twin := by
    simp only [G,Probe.move,B,Probe.scale,base,hr,hp,pow_zero,map_one,one_mul,
      comp_X,← mul_assoc,← map_mul,moved_twin]
  have hw : G.W = C (f A.F.f)*twin := by
    simp only [G,Probe.move,B,Probe.scale,base,hr,hp,pow_zero,map_one,one_mul,
      comp_X,moved_twin]
  have hz : f ((v⁻¹)^2*A.F.d) ≠ 0 := by
    intro he
    rw [he,map_zero,zero_mul] at hu
    exact hvg.hu hu
  refine ⟨G.Holds A.r,⟨?_,?_⟩,?_⟩
  · intro s t hsg ht' T hT hcard hg'
    have vl := Probe.scale_valid A.r hvg hg hsg.ne ht'
    have hg'' := linear vl hn (fun p hp => he p (hT hp)) (fun p hp => hy p (hT hp))
      (by omega) (fun p hp => Probe.scale_iff.mpr (hg' p hp))
    exact ⟨twin_sign hr hp hsg ht' hz hu hg'',fun _ _ h => hg''.implies
      (Probe.scale_iff.mpr h)⟩
  · intro s t hsg ht' T hT hg'
    have vl := Probe.scale_valid A.r hvg hg hsg.ne ht'
    have hT' : Free T Prod.fst Prod.snd A.F.Holds := fun p hp => hs p (hT hp)
    split
    · rename_i hpos
      subst s
      obtain ⟨hf₁,hf₂⟩ := twin_scale hu hw t
      rw [← hp,← hr] at hf₁ hf₂
      exact clean_square vl hdeg hr hf₁ hf₂ hn (fun p hp => he p (hT hp))
        (fun p hp => hx p (hT hp)) (fun p hp => hy p (hT hp))
        hT' (fun p hp => Probe.scale_iff.mpr (hg' p hp))
    exact (square vl hn (fun p hp => he p (hT hp)) (fun p hp => hx p (hT hp))
      (fun p hp => hy p (hT hp))
      hT' (fun p hp => Probe.scale_iff.mpr (hg' p hp))).trans (by omega)
  intro p hp
  have hl := (sc p hp).1
  rw [one_mul] at hl
  apply Probe.move_holds hh hl (sc p hp).2 ht
  apply Probe.scale_iff.mpr
  rw [one_mul,inv_mul_cancel_left₀ hv]
  exact base_iff.mpr (he p hp)

end Frame
end Directions.Biquad
