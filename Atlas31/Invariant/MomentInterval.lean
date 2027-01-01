/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Invariant.MomentFraction

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Atlas

namespace Moment

/-! Short rational intervals, certified by strict integer comparisons.
The quantity separated here is |P| + score(P). The size term is needed:
a 17-point and a 19-point entry both have score 1/12. -/

def shift (q : Spec) (k : ℕ) : ℤ := (k:ℤ) - 100003*(2*q.2.flatten.length+1)

def owns (q : Spec) (k : ℕ) : Bool :=
  let d := q.1
  let D := den q
  let N := (num q).times 100003
  let j := shift q k
  q.2.flatten.all scaleOK && Z.pos d D &&
    Z.pos d (N.minus (D.times j)) && Z.pos d ((D.times (j+1)).minus N)

def mark (P : Finset ℂ) : ℝ := 100003*((P.card:ℝ) + score P)

theorem owns_sound {q : Spec} {k : ℕ} (hq : q ∈ specs) (hc : owns q k = true) :
    (k:ℝ) < mark (model q) ∧ mark (model q) < k+1 := by
  simp only [owns,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hg,hd⟩,ha⟩,hb⟩ := hc
  have hd' := Z.pos_sound hd
  have ha' := Z.pos_sound ha
  have hb' := Z.pos_sound hb
  simp only [Z.sub_val,Z.times_val,sub_pos] at ha' hb'
  have hl := (lt_div_iff₀ hd').2 (show (shift q k:ℝ)*(den q).value q.1 <
      (num q).value q.1*(100003:ℤ) by rw [mul_comm];exact ha')
  have hu := (div_lt_iff₀ hd').2 (show (num q).value q.1*(100003:ℤ) <
      ((shift q k+1 : ℤ):ℝ)*(den q).value q.1 by rw [mul_comm _ ((den q).value q.1)];exact hb')
  rw [mark,score_fraction hq hg,(specs_valid q hq).2.2]
  unfold shift at hl hu
  push_cast at hl hu ⊢
  rw [mul_div_right_comm] at hl hu
  constructor <;> linarith only [hl,hu]

theorem unique_tag {P Q : Finset ℂ} {k m : ℕ} (he : mark P = mark Q)
    (ha : (k:ℝ) < mark P ∧ mark P < k+1) (hb : (m:ℝ) < mark Q ∧ mark Q < m+1) :
    k = m := by
  rw [he] at ha
  have h₁ : k < m+1 := by exact_mod_cast ha.1.trans hb.2
  have h₂ : m < k+1 := by exact_mod_cast hb.1.trans ha.2
  omega

theorem inequivalent_of_tags {L : List (Spec × ℕ)} (hp : L.map Prod.fst = specs)
    (hc : L.all (fun u => owns u.1 u.2) = true)
    (hd : (L.map Prod.snd).Nodup) :
    catalogue.Pairwise (fun P Q => ∀ F : PlaneMap, P.image F ≠ Q) := by
  have h : L.Pairwise (fun a b => a.2 ≠ b.2) := List.pairwise_map.mp hd
  have hv (a : Spec × ℕ) (ha : a ∈ L) :=
    owns_sound (hp ▸ List.mem_map_of_mem (f:=Prod.fst) ha : a.1 ∈ specs)
      (k:=a.2) (List.all_eq_true.mp hc a ha)
  rw [catalogue,←hp,List.map_map,List.pairwise_map]
  apply h.imp_of_mem
  intro a b ha hb hne F he
  change (model a.1).image F = model b.1 at he
  apply hne
  apply unique_tag _ (hv a ha) (hv b hb)
  have hs := invariant he
  have hn : (model a.1).card = (model b.1).card := by
    rw [←he,card_image_of_injective _ F.injective]
  rw [mark,mark,hs,hn]

end Moment

end Atlas

end Directions.Critical
