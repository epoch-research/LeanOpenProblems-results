import Submission.PivotRoute
/-! From many heavy segments to a pivot. Count distinct last neighbors, not
walks ending in a last edge. -/
namespace E571.Route
open Function Finset SimpleGraph E571.Route.Seq
noncomputable section
variable {W : Type} [Fintype W]

def reachableAt (G : SimpleGraph W) (t : ℕ) (w : W) : Finset W := by
  classical exact (univ.filter (fun p : Seq W t => Walk G p ∧ get p 0 = w)).image (get · t)
lemma reach_mem {G : SimpleGraph W} {l : ℕ} {p : Seq W l} (hp : Walk G p) {a t : ℕ} (ha : a+t ≤ l) :
    get p (a+t) ∈ reachableAt G t (get p a) := by
  classical
  apply mem_image.mpr; exact ⟨cut a t p,mem_filter.mpr ⟨mem_univ _,hp.cut ha,by simp⟩,by simp⟩
lemma reach_card (G : SimpleGraph W) [DecidableRel G.Adj] {D : ℕ} (hd : ∀ w, G.degree w ≤ D) (t : ℕ) (w : W) :
    (reachableAt G t w).card ≤ D^t := by
  classical
  apply card_image_le.trans
  simpa using extensions G hd (l := t) (a := 0) (j := 0) (by omega) _
    (fun p hp => (mem_filter.mp hp).2.1) (fun _ => w) (by
      intro p hp; funext i; have : i.val = 0 := by omega
      simpa [cut,this] using (mem_filter.mp hp).2.2)

lemma inc_pairs (R : W → W → Prop) [DecidableRel R] (X Y : Finset W) :
    ((X ×ˢ Y).filter (fun z : W × W => R z.1 z.2)).card = inc R X Y := by
  classical
  let T := (X ×ˢ Y).filter (fun z : W × W => R z.1 z.2)
  rw [cards_by T Y Prod.snd (fun _ h => (mem_product.mp (mem_filter.mp h).1).2),inc]
  apply sum_congr rfl; intro y hy
  apply card_bij' (fun z _ => z.1) (fun x _ => (x,y)) <;> simp [T,hy] <;> aesop

def pivotH (H : Shape) := Fintype.card H.V + 1
def pivotD (H : Shape) (K Z A b : ℕ) := 2*tupleC (Z*A) K b*pivotH H
def pivotL (H : Shape) (m K Z A b : ℕ) := greedyM H m * (K^b*tupleB (Z*A) K b (pivotH H)+1) + greedyM H m + 1

/-- `Q` consists of witnessed heavy segments; flexibility is *global*, not
restricted to the star centered at the chosen second vertex. -/
theorem pivot_mass (H : Shape) (b r K Z A : ℕ) (hb : 1 ≤ b) (G : SimpleGraph W) [DecidableRel G.Adj]
    [Nonempty W] (d : ℕ) (hd : pivotD H K Z A b < d) (hdeg : ∀ w, G.degree w ≤ K*d)
    {l : ℕ} (P : Finset (Seq W l)) (a : ℕ) (Q : Finset (Seq W (b+1))) (hQ : Q ⊆ traces P a (b+1))
    (hwalk : ∀ p ∈ Q, Walk G p) (hc : Cap P (a+1) b A)
    (hr : ∀ p ∈ Q, Flexible G (b+1) (pivotL H (b+r) K Z A b) (get p 0) (get p (b+1)))
    (hmass : Fintype.card W * d^(b+1) ≤ Z*Q.card) : Routed H (b+r) G := by
  classical
  obtain ⟨w,_,hw⟩ := max_fiber Q univ (get · 1) (by simp) univ_nonempty
  let T := fiber Q (get · 1) w
  let X := G.neighborFinset w
  let Y := reachableAt G b w
  let R := Flexible G (b+1) (pivotL H (b+r) K Z A b)
  have hcnt : T.card ≤ inc R X Y * A := by
    rw [← inc_pairs]; apply bound_by _ _ endpoints
    · intro p hp
      obtain ⟨hp,hp1⟩ := mem_fiber.mp hp
      have hw' := hwalk p hp
      apply mem_filter.mpr; refine ⟨mem_product.mpr ⟨?_,?_⟩,hr p hp⟩
      · change get p 0 ∈ G.neighborFinset w; simpa [← hp1] using (hw' 0 (by omega)).symm
      · simpa [Y,endpoints,hp1,show 1+b=b+1 by omega] using reach_mem hw' (a := 1) (t := b) (by omega)
    · rintro ⟨x,y⟩ _
      apply le_trans _ (hc (w,y))
      apply card_le_card_of_injOn (cut 1 b)
      · intro p hp; obtain ⟨hT,he⟩ := mem_fiber.mp hp; obtain ⟨hpQ,h1⟩ := mem_fiber.mp hT
        obtain ⟨q,hq,hqp⟩ := mem_traces.mp (hQ hpQ)
        apply mem_fiber.mpr; constructor
        · rw [← hqp,cut_cut _ _ (by omega)]; exact trace_mem hq _ _
        · apply Prod.ext
          · simpa [endpoints] using h1
          · simpa [endpoints,show 1+b=b+1 by omega] using congrArg Prod.snd he
      · intro p hp q hq he; apply ext_get; intro i hi
        rcases Nat.eq_zero_or_pos i with rfl|hi'
        · exact congrArg Prod.fst ((mem_fiber.mp hp).2.trans (mem_fiber.mp hq).2.symm)
        · simpa only [cut_get _ _ (show i-1 ≤ b by omega),show 1+(i-1)=i by omega] using congrArg (get · (i-1)) he
  have hmany : d^(b+1) ≤ (Z*A)*inc R X Y := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := W))
    calc Fintype.card W*d^(b+1) ≤ Z*Q.card := hmass
         _ ≤ Z*(Fintype.card W*T.card) := Nat.mul_le_mul_left _ (by simpa using hw)
         _ ≤ Z*(Fintype.card W*(inc R X Y*A)) := by gcongr
         _ = _ := by ring
  obtain ⟨U,hU,huc,S,_,hS,hSc,hflex⟩ := dense_tuple R X Y d K (Z*A) b (pivotH H)
    (by simpa [X] using hdeg w) (reach_card G hdeg b w) hmany hd
  have hUpos : U.Nonempty := card_pos.mp (by rw [huc]; unfold pivotH; omega)
  obtain ⟨x,hx⟩ := hUpos
  let B := reachableAt G b x
  let M := greedyM H (b+r)
  let L := pivotL H (b+r) K Z A b
  have hlast (y) (hy : y ∈ S) : L < (below G.Adj B y).card := by
    by_contra! hbad
    obtain ⟨p,hp,_,he,havoid⟩ := hflex x hx y hy _ hbad
    apply havoid b hb (by omega); apply mem_below.mpr
    have h0 : get p 0 = x := congrArg Prod.fst he
    have h1 : get p (b+1) = y := congrArg Prod.snd he
    exact ⟨by simpa [B,h0] using reach_mem hp (a := 0) (t := b) (by omega),h1 ▸ hp b (by omega)⟩
  have hBc : B.card ≤ (K^b*tupleB (Z*A) K b (pivotH H))*S.card := by
    calc B.card ≤ (K*d)^b := reach_card G hdeg b x
         _ = K^b*d^b := mul_pow ..
         _ ≤ _ := (Nat.mul_le_mul_left _ hSc).trans_eq (by ring)
  have he : M*(B.card+S.card) < inc G.Adj B S := by
    have hL : M*(B.card+S.card) ≤ L*S.card := by
      calc M*(B.card+S.card) ≤ M*((K^b*tupleB (Z*A) K b (pivotH H))*S.card+S.card) := by gcongr
           _ = (M*(K^b*tupleB (Z*A) K b (pivotH H)+1))*S.card := by ring
           _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [L,M,pivotL]; omega)
    apply hL.trans_lt; unfold inc; simpa [Nat.mul_comm] using sum_lt_sum_of_nonempty hS hlast
  obtain ⟨B',_,S',hsub,hb',hs',hm1,hm2⟩ := peel G.Adj B S M he
  apply pivot_route H b r G w U B' S' (by rw [huc]; unfold pivotH; omega) (fun x hx => by simpa [X] using hU hx) hb' hs' hm1 hm2
  intro x hx y hy F hF; apply hflex x hx y (hsub hy) F; exact hF.trans (by dsimp [pivotL]; omega)
end
end E571.Route
