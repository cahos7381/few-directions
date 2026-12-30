/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.RichDigits

/-!
# Exponentially long strings in linearly growing sumsets
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Rich

variable {A X P Q U : Finset ℂ} {K n L M C B s b t u : ℕ} {d x y : ℂ}

theorem digits_add
    (hx : x ∈ (A-A)-(A-A)) (hy : y ∈ t • A - t • A) :
    x+y ∈ (2+t) • A - (2+t) • A := by
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_sub.mp hx
  obtain ⟨c,hc,f,hf,rfl⟩ := mem_sub.mp hv
  obtain ⟨g,hg,h,hh,rfl⟩ := mem_sub.mp hw
  obtain ⟨p,hp,q,hq,rfl⟩ := mem_sub.mp hy
  rw [add_nsmul,two_smul ℕ]
  exact mem_sub.mpr ⟨_,mem_add.mpr ⟨_,mem_add.mpr ⟨_,hc,_,hh,rfl⟩,_,hp,rfl⟩,
    _,mem_add.mpr ⟨_,mem_add.mpr ⟨_,hf,_,hg,rfl⟩,_,hq,rfl⟩,by abel⟩

theorem string (hb : 0 < b)
    (hc : ∀ j : ℕ, j < s → ∀ t : ℕ, t ≤ b → t • (b^j • d) ∈ (A-A)-(A-A))
    (hu : u < b^s) : u • d ∈ (2*s) • A - (2*s) • A := by
  induction s generalizing u d with
  | zero =>
    rw [pow_zero] at hu
    simp [show u=0 by omega]
  | succ s ih =>
    rw [pow_succ'] at hu
    have hc' (j : ℕ) (hj : j < s) (t : ℕ) (ht : t ≤ b) :
        t • (b^j • (b • d)) ∈ (A-A)-(A-A) := by
      rw [←mul_nsmul d b (b^j),←pow_succ']
      exact hc _ (Nat.succ_lt_succ hj) _ ht
    have he := ih hc' (Nat.div_lt_of_lt_mul hu)
    have ht := hc 0 (Nat.zero_lt_succ s) (u%b) (Nat.mod_lt _ hb).le
    rw [pow_zero,one_smul] at ht
    have h := digits_add ht he
    rw [←mul_nsmul,←add_nsmul,Nat.mod_add_div] at h
    rwa [show 2*s.succ = 2+2*s by omega]

theorem translate (ha : A.Nonempty) (hk : (A-A).card ≤ K*A.card)
    (hl : LineBound A B) (hd : d ≠ 0)
    (hu : ∀ u : ℕ, u < L → u • d ∈ t • A - t • A) :
    L ≤ B*K^(2*t+1) := by
  let f : ℕ × ℂ → ℂ := fun p => p.1 • d + p.2
  let F := (t+1) • A - t • A
  have hf : ∀ p ∈ range L ×ˢ A, f p ∈ F := by
    intro p hp
    obtain ⟨hj,hx⟩ := mem_product.mp hp
    obtain ⟨y,hy,z,hz,he⟩ := mem_sub.mp (hu _ (mem_range.mp hj))
    unfold F
    rw [add_nsmul,one_smul]
    refine mem_sub.mpr ⟨_,mem_add.mpr ⟨_,hy,_,hx,rfl⟩,_,hz,?_⟩
    dsimp [f]
    rw [←he]
    abel
  have hc (w) (_ : w ∈ F) : ((range L ×ˢ A).filter fun p => f p=w).card ≤ B := by
    let T := (range L ×ˢ A).filter fun p => f p=w
    have hi : Set.InjOn Prod.snd (↑T : Set (ℕ × ℂ)) := by
      intro p hp q hq he'
      have hw := ((mem_filter.mp hp).2).trans (mem_filter.mp hq).2.symm
      change p.1 • d + p.2 = q.1 • d + q.2 at hw
      change p.2=q.2 at he'
      rw [he'] at hw
      have heq : (p.1 : ℝ) • d = (q.1 : ℝ) • d := by
        rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
        exact add_right_cancel hw
      exact Prod.ext (Nat.cast_injective (R:=ℝ) (smul_left_injective ℝ hd heq)) he'
    change T.card ≤ B
    rw [←card_image_of_injOn hi]
    apply hl.by_diff (p:=w) (v:=d)
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact (mem_product.mp (mem_filter.mp hp).1).2
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    refine ⟨-(p.1 : ℝ),?_⟩
    rw [neg_smul,Nat.cast_smul_eq_nsmul,← (mem_filter.mp hp).2]
    dsimp [f]
    abel
  have hs := (card_le_mul_card_image_of_maps_to hf B hc).trans
    (Nat.mul_le_mul_left B (LineBound.iterated ha hk (t+1) t))
  rw [card_product,card_range,← mul_assoc,show t+1+t=2*t+1 by omega] at hs
  exact Nat.le_of_mul_le_mul_right hs (card_pos.mpr ha)

theorem exposure (ha : A.Nonempty) (hk : (A-A).card ≤ K*A.card)
    (hp : 0 < K) (hn : (alphabet K (2*K^4))^s < (A-A).card)
    (hl : LineBound A B) : 2^s ≤ B*K := by
  obtain ⟨d,hd,hc⟩ := common_digits ha hk hp hn
  have he := translate ha hk hl hd
    (fun _ h => string (by positivity : 0 < 2*K^4) hc h)
  rw [mul_pow,←pow_mul,show 2*(2*s)+1=4*s+1 by omega,pow_succ K (4*s)] at he
  exact Nat.le_of_mul_le_mul_right
    (he.trans_eq (show B*(K^(4*s)*K)=B*K*K^(4*s) by ring)) (by positivity)

end Directions.BandGap.Lift.Rich
