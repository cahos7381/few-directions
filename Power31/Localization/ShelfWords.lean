/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShelfRecord

/-!
# A uniform inverse estimate for anchored contacts
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Rank.Projection Angles
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


open _root_.Directions.BandGap.Lift.Duo Rank.Wild.Flow
variable {f g : ℂ → ℂ}

def book (P : Finset ℂ) (S H k : ℕ) :=
  (range S).biUnion fun i =>
    let Q := nearby P H (i+S*k)
    Q ×ˢ Q ×ˢ Q

theorem book_bound (P : Finset ℂ) (S H k : ℕ) :
    (book P S H k).card ≤ (2*H+1)^3*S := by
  apply card_biUnion_le.trans
  refine (sum_le_card_nsmul _ _ ((2*H+1)^3) ?_).trans ?_
  · intro i _
    rw [card_product,card_product,←mul_assoc,←sq,←pow_succ]
    exact Nat.pow_le_pow_left (nearby_size ..) _
  rw [smul_eq_mul,card_range,mul_comm]

theorem book_use (hc : Rank.Projection.Clean P) (hs : 0 < S) (h : Word P H f g e)
    (hk : tick P e.1 e.2/S = k) : raysCode f g e ∈ book P S H k := by
  have hi := Nat.mod_add_div (tick P e.1 e.2) S
  rw [hk] at hi
  refine mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.mod_lt (tick P e.1 e.2) hs),?_⟩
  simp only [hi,raysCode,mem_product]
  exact ⟨record hc h.src h.tgt h.edge ⟨by omega,by omega⟩,
    record hc h.fst h.tgt h.first_hit.1 h.first_hit.2,
    record hc h.snd h.tgt h.second_hit.1 h.second_hit.2⟩

theorem words_bound (hc : Rank.Projection.Clean P) (hs : 0 < S)
    (he : ∀ e ∈ E, Word P H f g e) (hk : ∀ e ∈ E, tick P e.1 e.2/S = k) :
    (E.image (word f g)).card ≤ (2*H+1)^3*S := by
  refine (rays_count (words_sample he)).trans (le_trans ?_ (book_bound P S H k))
  apply card_le_card
  intro w hw
  obtain ⟨e,h,rfl⟩ := mem_image.mp hw
  exact book_use hc hs (he e h) (hk e h)

/-- A conic may be much larger than the line bound. -/
def SmallTraces (P : Finset ℂ) (S C : ℕ) :=
  ∀ U ⊆ P, General U → OnConic U → C*U.card < S

theorem short_gift (hu : U ⊆ P) (hv : V ⊆ P)
    (hb : LineBound P B) (ht : C*(B+1)^(Rich.power C+1) < S)
    (hg : SmallTraces P S C) (hs : E ⊆ U ×ˢ V) (h : Gift U V E S C) : False := by
  rcases h with ⟨d,A,hA,hn,he⟩|⟨x,_,A,hA,ha,ho,hn⟩
  · have h₀ : A ⊆ P := by
      intro x hx
      exact hu (mem_product.mp (hs (Rich.mem_parallel.mp (hA hx)))).1
    have h₁ := Rich.energy_power (hb.mono h₀) he
    exact ht.not_ge (hn.trans (Nat.mul_le_mul_left _ (h₁.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _)))))
  exact (hg _ (hA.trans hv) ha (sub_conic ho (subset_insert ..))).not_ge hn

theorem few_words (q D H : ℕ) :
    ∃ C, 0 < C ∧ ∀ {P U : Finset ℂ} {S B k : ℕ} {E : Finset (ℂ × ℂ)} {f g : ℂ → ℂ},
      Rank.Projection.Clean P → LineBound P B → U ⊆ P → U.card ≤ D*S →
      C*(B+1)^(Rich.power C+1) < S → SmallTraces P S C →
      E ⊆ U ×ˢ U → (∀ e ∈ E, Word P H f g e) →
      (∀ e ∈ E, tick P e.1 e.2/S = k) → q*E.card < S^2 := by
  let K := q+D+(2*H+1)^3
  obtain ⟨C,hc,h⟩ := _root_.Directions.BandGap.Lift.Duo.inverse K
  refine ⟨C,hc,?_⟩
  intro P U S B k E f g hp hb hu hd ht hg hs he hk
  have hn : 0 < S := by omega
  have hw := words_bound hp hn he hk
  have h₁ : U.card ≤ K*S := hd.trans (Nat.mul_le_mul_right _ (by unfold K;omega))
  have h₂ : C*B < S := lt_of_le_of_lt (Nat.mul_le_mul_left _
    ((Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))) ht
  by_contra! hm
  apply short_gift hu hu hb ht hg hs
  exact h (words_sample he) hs h₁ h₁
    (hm.trans (Nat.mul_le_mul_right _ (by unfold K;omega)))
    (hw.trans (Nat.mul_le_mul_right _ (by unfold K;omega))) (hb.mono hu) h₂

end Directions.BandGap.Lift.Shelves
