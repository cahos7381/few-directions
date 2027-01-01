/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShelfPacket

/-!
# A finite bound on persistent packets with no restrictions on actual slope gaps
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Rank.Projection Angles
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


theorem packet_cost (hq : 0 < q) (hc : Rank.Projection.Clean P) (hb : LineBound P B)
    (hd : (lines P).card ≤ D*P.card) (hs : 0 < S) (hn : S ≤ P.card) (hr : S*S ≤ R)
    (hk : K = 2304*q) (hb' : 18*q*B ≤ P.card) (hf : q*(K*(D+1))*(2*H) ≤ S)
    (hrec : q*(K*(2*H+1))*(records P S L H).card ≤ P.card^2) :
    q*(packets P L H R).card ≤ 3*P.card^2 := by
  let X := (packets P L H R).filter (Short P K)
  let A := X.filter fun e => border S H (tick P e.1 e.2)
  let Z := X.filter fun e => ¬border S H (tick P e.1 e.2)
  have hu : packets P L H R ⊆ Rich.richPairs P K ∪ A ∪ Z := by
    intro e he
    by_cases ht : K ≤ Rich.occupancy P e.1 e.2
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp he).1,ht⟩))
    have hx : e ∈ X := mem_filter.mpr ⟨he,(mem_filter.mp he).1,lt_of_not_ge ht⟩
    by_cases ha : border S H (tick P e.1 e.2)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,ha⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hx,ha⟩)
  have hh (e) (h : e ∈ X) := (mem_filter.mp h).2
  have hrich : q*(Rich.richPairs P K).card ≤ P.card^2 := hk ▸ rich_charge hq hb hb'
  have hA : q*A.card ≤ P.card^2 := fee hs (border_charge hc hs hn hd
    (fun _ h => hh _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)) hf
  have hZ : q*Z.card ≤ P.card^2 := by
    rw [mul_assoc] at hrec
    apply le_trans _ hrec
    apply Nat.mul_le_mul_left
    exact record_bound hc hs hr (fun _ h => hh _ (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2)
      (fun _ h => (mem_filter.mp h).2)
  have hm := Nat.mul_le_mul_left q ((card_le_card hu).trans
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)))
  rw [mul_add,mul_add] at hm
  omega

/-- Both the hypothesis on the maximum collinearity and that on the conic
traces are explicit. The rank tolerance L occurs only in the loss term. -/
theorem packets_sparse (q D H : ℕ) :
    ∃ F G, 0 < F ∧ 0 < G ∧ ∀ {P : Finset ℂ} {S L R B : ℕ},
      Rank.Projection.Clean P → LineBound P B → (lines P).card ≤ D*P.card →
      S*S ≤ P.card → S*S ≤ R → F*(B+1)^G < S → SmallTraces P S F →
      F*(loss L P.card + 2*(2*H)) < S → q*(packets P L H R).card < P.card^2 := by
  let a := 3*(q+1)
  let K := 2304*a
  let W := a*(K*(2*H+1))
  obtain ⟨C,f,hC,hCf,h⟩ := doubles_sparse (2*W) D (2*H)
  let F := a*(K*(D+1)) + f + 18*a
  have ha : 0 < a := by unfold a;omega
  have hF : f ≤ F := by unfold F;omega
  refine ⟨F,Rich.power C+1,by omega,Nat.succ_pos _,?_⟩
  intro P S L R B hc hb hd hn hr ht hg hf
  have hs : 0 < S := by omega
  have hn' := (Nat.le_mul_of_pos_right S hs).trans hn
  have hb' : 18*a*B ≤ P.card := by
    apply le_trans _ (ht.le.trans hn')
    exact Nat.mul_le_mul (Nat.le_add_left ..)
      ((Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))
  have h₁ : a*(K*(D+1))*(2*H) ≤ S :=
    (Nat.mul_le_mul (show a*(K*(D+1)) ≤ F by unfold F;omega)
      (show 2*H ≤ loss L P.card + 2*(2*H) by omega)).trans hf.le
  have h₂ : SmallTraces P S C := fun U hu h₀ ho =>
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (hCf.trans hF)) (hg _ hu h₀ ho)
  have hdbl (up) := h (up:=up) hc hb hd hn
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hF) ht) h₂
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hF) hf)
  have h₃ : W*(records P S L H).card ≤ P.card^2 := by
    have hp := hdbl true
    have hm := hdbl false
    apply le_trans (Nat.mul_le_mul_left W (card_union_le ..))
    rw [mul_add]
    rw [mul_assoc] at hp hm
    omega
  have h₄ := packet_cost ha hc hb hd hs hn' hr rfl hb' h₁ h₃
  have hn'' : 0 < P.card^2 := pow_pos (hs.trans_le hn') 2
  unfold a at h₄
  rw [mul_assoc,add_mul,one_mul] at h₄
  by_cases he : (packets P L H R).card = 0
  · rw [he,mul_zero];exact hn''
  omega

end Directions.BandGap.Lift.Shelves
