module

public import Directions.NearMinimum.DilationMap

/-!
# Counting transformation matches by two preimages and the first image
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Dilations

open Corners Grid Views
open scoped Classical

variable {P S O X Y A B U V : Finset ℂ} {s : ℂ → ℝ} {p q x y u v z w a b : ℂ}
    {n r k c m L N K M T H W R : ℕ} {f : ℝ × ℂ} {i j l : ℂ × ℂ} {t α β : ℝ}
    {G : Finset (ℝ × ℂ)}

def excess (P : Finset ℂ) (f : ℝ × ℂ) := (source P f).card - 1

theorem pair_budget (hp : General P) (hg : ∀ f ∈ G, f.1 ≠ 0) :
    ∑ f ∈ G, (source P f).offDiag.card ≤ P.card^3 := by
  let T := G.sigma fun f => (source P f).offDiag
  have he : T.card = ∑ f ∈ G, (source P f).offDiag.card := card_sigma _ _
  rw [←he,show P.card^3=(P ×ˢ P ×ˢ P).card by simp [card_product];ring]
  apply card_le_card_of_injOn (fun t => (t.2.1,t.2.2,act t.1 t.2.1))
  · intro t ht
    obtain ⟨_,ht⟩ := mem_sigma.mp ht
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp ht
    exact mem_product.mpr ⟨(mem_filter.mp ha).1,mem_product.mpr
      ⟨(mem_filter.mp hb).1,(mem_filter.mp ha).2⟩⟩
  rintro ⟨f,p,q⟩ hf ⟨g,p',q'⟩ hg' he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,he⟩ := he
  obtain ⟨hf,h₁⟩ := mem_sigma.mp hf
  obtain ⟨hg',h₂⟩ := mem_sigma.mp hg'
  have ht := match_unique hp (hg _ hf) (hg _ hg') h₁ h₂ he
  change f=g at ht
  rw [ht]

theorem excess_bound (hp : General P) (hg : ∀ f ∈ G, f.1 ≠ 0) :
    ∑ f ∈ G, (excess P f)^2 ≤ P.card^3 := by
  apply le_trans _ (pair_budget hp hg)
  apply sum_le_sum
  intro f _
  rw [offDiag_card,excess]
  generalize (source P f).card = n
  cases n with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel,show (n+1)*(n+1) = (n+1)*n+(n+1) by ring]
              rw [Nat.add_sub_cancel];nlinarith

theorem work_map (hv : Valid s S) :
    work P S s ≤ ∑ i ∈ S ×ˢ S, (source P (relative s i)).card := by
  let T := (S ×ˢ S).sigma (fun i => source P (relative s i))
  rw [←show T.card = ∑ i ∈ S ×ˢ S, (source P (relative s i)).card from card_sigma _ _]
  let f : (ℂ × ℂ) × (ℂ × ℂ) → Σ _ : ℂ × ℂ, ℂ := fun t => ⟨(t.1.1,t.2.1),t.2.2⟩
  have key {x y p q : ℂ} (h : ((x,p),(y,q)) ∈ equal (S ×ˢ P) (view s)) :
      x ∈ S ∧ y ∈ S ∧ p ∈ P ∧ q ∈ P ∧ act (relative s (x,y)) q = p := by
    obtain ⟨ha,hb,he⟩ := eq_mem.mp h
    obtain ⟨hx,hp⟩ := mem_product.mp ha
    obtain ⟨hy,hq⟩ := mem_product.mp hb
    exact ⟨hx,hy,hp,hq,linked (hv _ hx) he⟩
  apply card_le_card_of_injOn f
  · rintro ⟨⟨x,p⟩,⟨y,q⟩⟩ ht
    obtain ⟨hx,hy,hp,hq,he⟩ := key ht
    exact mem_sigma.mpr ⟨mem_product.mpr ⟨hx,hy⟩,mem_filter.mpr ⟨hq,
      show act (relative s (x,y)) q ∈ P by rwa [he]⟩⟩
  rintro ⟨⟨x,p⟩,⟨y,q⟩⟩ ht ⟨⟨x',p'⟩,⟨y',q'⟩⟩ ht' he
  have ha : (x,y) = (x',y') := congrArg Sigma.fst he
  have hb : q = q' := congrArg (fun i => i.2) he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
  subst q'
  rw [←(key ht).2.2.2.2,←(key ht').2.2.2.2]


def mult (S : Finset ℂ) (s : ℂ → ℝ) := energy (S ×ˢ S) (relative s)

theorem work_estimate (hp : General P) (hv : Valid s S) :
    (work P S s - S.card^2)^2 ≤ mult S s * P.card^3 := by
  let D := S ×ˢ S
  let G := D.image (relative s)
  let z := freq D (relative s)
  have hz : ∀ i ∈ D, relative s i ∈ G := fun _ hi => mem_image_of_mem _ hi
  have hg : ∀ f ∈ G, f.1 ≠ 0 := by
    intro f h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hi
    exact div_ne_zero (hv _ ha) (hv _ hb)
  have hbound : work P S s ≤ S.card^2 + ∑ f ∈ G, z f * excess P f := by
    apply (work_map hv).trans
    have he : ∑ i ∈ D, excess P (relative s i) = ∑ f ∈ G, z f * excess P f := by
      rw [←sum_fiberwise_of_maps_to hz]
      apply sum_congr rfl
      intro f _
      rw [sum_congr rfl (fun _ hi => congrArg (excess P) (mem_filter.mp hi).2),
        sum_const,smul_eq_mul]
      have hh : (D.filter fun i => relative s i=f).card = z f := by
        unfold z freq
        congr 1
        ext i
        simp
      exact congrArg (· * excess P f) hh
    rw [←he,show S.card^2 = ∑ _ ∈ D, 1 by simp [D,sq],←sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold excess
    omega
  refine le_trans (Nat.pow_le_pow_left (Nat.sub_le_iff_le_add'.mpr hbound) 2) ?_
  refine (sum_mul_sq_le_sq_mul_sq G z (excess P)).trans ?_
  exact Nat.mul_le_mul (freq_sq_sum hz).le (excess_bound hp hg)

end Dilations

end Directions
