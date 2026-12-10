import Submission.Parts.RichCore
import Submission.Parts.RichBuild

/-! Many heavy segments force a complete link. After common-neighbor selection it suffices
to count last edges of paths from one *fixed* left branch: their penultimate vertices
number at most `D^m`, not `D^(m+1)`. -/
namespace ET.LinkProof
open Finset
noncomputable section
variable {V : Type}

/-- Integrate the last-edge count and pruning starting from common rich terminals. -/
lemma fixed_branch_core [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    {k m s d K B C H : ℕ} (hm : m ≤ k) (hs : 0 < s) (hd : 0 < d) (hK : 0 < K)
    (hg : ∀ v, G.degree v ≤ K*d) (P : Finset (Seq V (m+1))) (hP : ∀ p ∈ P, Walks G p)
    (hi : ∀ p ∈ P, Function.Injective p) (thin : Thin P m B)
    (w : V) (A T : Finset V) (hA : A.card = s) (ha : ∀ x ∈ A, G.Adj w x)
    (ht : d^m ≤ C*T.card) (hT : T.card ≤ (K*d)^m)
    (hbig : ∀ x ∈ A, ∀ y ∈ T, H ≤ (fib P ends (x,y)).card)
    (hH : (reserve k s+1)*(2*K^m)*C*B < H) (hH' : reserve k s*m*(B*B) < H) : Full G c k s := by
  classical
  let D := K*d
  have hD : 0 < D := Nat.mul_pos hK hd
  let M := reserve k s+1
  obtain ⟨a,ha'⟩ := card_pos.mp (hA ▸ hs : 0 < A.card)
  let star := P.filter (fun p => pt p 0 = a ∧ pt p (m+1) ∈ T)
  let pre := subfam star 0 m
  let Z := pre.image (pt · m)
  have hpre (p) (hp : p ∈ star) : seg 0 m p ∈ pre := mem_image_of_mem _ hp
  have hpc : pre.card ≤ D^m := by
    refine start_bound G hD hg ?_ a ?_
    · intro q hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact walk_seg (hP _ (mem_filter.mp hp).1) (by omega)
    · intro q hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      simpa [pt_seg] using (mem_filter.mp hp).2.1
  have hzc : Z.card ≤ D^m := card_image_le.trans hpc
  have htp : 0 < T.card := by by_contra! e; rw [Nat.eq_zero_of_le_zero e,mul_zero] at ht; have := pow_pos hd m; omega
  have lower : T.card*H ≤ star.card := by
    have hh : Set.MapsTo (fun p : Seq V (m+1) => pt p (m+1)) ↑star ↑T := by
      intro p hp; change p ∈ star at hp; exact (mem_filter.mp hp).2.2
    rw [card_eq_sum_card_fiberwise hh]
    apply T.card_nsmul_le_sum
    intro y hy
    refine (hbig a ha' y hy).trans (card_le_card ?_)
    intro p hp; obtain ⟨hp,he⟩ := mem_fib.mp hp
    obtain ⟨hx,hy'⟩ := Prod.mk.inj he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hx,hy' ▸ hy⟩,hy'⟩
  let edge (p : Seq V (m+1)) := (pt p m,pt p (m+1))
  let E := star.image edge
  have es (e) (he : e ∈ E) : e.1 ∈ Z ∧ e.2 ∈ T ∧ G.Adj e.1 e.2 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    refine ⟨?_,(mem_filter.mp hp).2.2,hP p (mem_filter.mp hp).1 m (by omega)⟩
    simpa [Z,edge,pt_seg] using mem_image_of_mem (pt · m) (hpre p hp)
  have hub : star.card ≤ E.card*B := by
    apply count_fib star E edge _ (fun p hp => mem_image_of_mem _ hp)
    intro e he; refine (count_inj (T := fib (subfam P 0 m) ends (a,e.1)) (seg 0 m) ?_ ?_).trans (thin _ _ (by omega) (by omega) _)
    · intro p hp; obtain ⟨hstar,hedge⟩ := mem_fib.mp hp
      refine mem_fib.mpr ⟨mem_image_of_mem _ (mem_filter.mp hstar).1,?_⟩
      exact Prod.ext (by simpa [ends,pt_seg] using (mem_filter.mp hstar).2.1) (by simpa [ends,pt_seg,edge] using congrArg Prod.fst hedge)
    · intro p hp q hq he'; apply seq_ext; intro i hi
      by_cases h : i ≤ m
      · simpa [pt_seg _ _ _ h] using congrArg (pt · i) he'
      · have : i=m+1 := by omega
        subst i; exact congrArg Prod.snd ((mem_fib.mp hp).2.trans (mem_fib.mp hq).2.symm)
  have hec : E.card ≤ volume G.Adj Z T := by
    let I := Z.sigma (fun z => T.bipartiteAbove G.Adj z)
    have h : E.card ≤ I.card := count_inj (fun e => (⟨e.1,e.2⟩ : Sigma fun _ : V => V)) (by
      intro e he; obtain ⟨hz,hy,hg⟩ := es _ he; exact mem_sigma.mpr ⟨hz,mem_filter.mpr ⟨hy,hg⟩⟩)
      (fun _ _ _ _ eq => Prod.ext (congrArg Sigma.fst eq) (congrArg (fun z => z.2) eq))
    refine h.trans_eq ?_; rw [show I.card = _ from card_sigma ..]; unfold volume
    apply sum_congr rfl; intro x hx; congr 1; ext y; simp [bipartiteAbove]
  have hvol : M*(Z.card+T.card) < volume G.Adj Z T := by
    have hsum : Z.card+T.card ≤ 2*K^m*d^m := by simpa [D,mul_pow,two_mul,add_mul] using Nat.add_le_add hzc hT
    have hb : M*(Z.card+T.card)*B < volume G.Adj Z T * B := calc
      _ ≤ M*(2*K^m*(C*T.card))*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hsum.trans (Nat.mul_le_mul_left _ ht)))
      _ = (M*(2*K^m)*C*B)*T.card := by ac_rfl
      _ < H*T.card := Nat.mul_lt_mul_of_pos_right hH htp
      _ = T.card*H := Nat.mul_comm ..
      _ ≤ _ := lower.trans (hub.trans (Nat.mul_le_mul_right _ hec))
    exact Nat.lt_of_mul_lt_mul_right hb
  obtain ⟨U,hUz,W,hWt,⟨u₀,hu₀⟩,⟨y₀,hy₀⟩,hUW,hWU⟩ := min_core G.Adj M Z T hvol
  let nb (S : Finset V) (b : V) := @Finset.filter V (G.Adj b) (fun _ => Classical.propDecidable _) S
  have hu (b) (hb : b ∈ U) : M ≤ (nb W b).card := hUW b hb
  have hv (b) (hb : b ∈ W) : M ≤ (nb U b).card := by
    refine (hWU b hb).trans (card_le_card ?_)
    intro x hx; simp only [bipartiteBelow,mem_filter] at hx; simp only [nb,mem_filter]; exact ⟨hx.1,hx.2.symm⟩
  let side (i : ℕ) := if Even i then W else U
  apply build_full hm G c w A hA ha side
  · intro i; change M ≤ (side i).card
    unfold side; split
    · exact (hu _ hu₀).trans (@card_filter_le V W (G.Adj u₀) (fun _ => Classical.propDecidable _))
    · exact (hv _ hy₀).trans (@card_filter_le V U (G.Adj y₀) (fun _ => Classical.propDecidable _))
  · intro i b hb; change M ≤ (nb (side i) b).card; by_cases h : Even i
    · simpa [side,h] using hu b (by simpa [side,Nat.even_add_one,h] using hb)
    · simpa [side,h] using hv b (by simpa [side,Nat.even_add_one,h] using hb)
  · intro x hx z hz S hSc
    have hz' : z ∈ W := by simpa [side] using hz
    apply avoid_rich P thin hP hi x z S
    exact ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hSc)).trans_lt hH').trans_le (hbig _ hx _ (hWt hz'))

/-- The richness threshold is chosen *after* the lower-length multiplicity bound `B`
and the reciprocal heavy-segment density `b`. Neither of these depends on the threshold. -/
lemma heavy_forces (k m s K B b : ℕ) (hm : m ≤ k) (hs : 0 < s) (hK : 0 < K) (hB : 0 < B) (hb : 0 < b) :
    ∃ H : ℕ, 0 < H ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool)
    (d : ℕ), H ≤ d → 0 < Fintype.card V → (∀ v, G.degree v ≤ K*d) →
    ∀ (P : Finset (Seq V (m+1))), (∀ p ∈ P, Walks G p) → (∀ p ∈ P, Function.Injective p) → Thin P m B →
      Fintype.card V*d^(m+1) ≤ b*P.card → (∀ p ∈ P, H ≤ (fib P ends (ends p)).card) → Full G c k s := by
  classical
  -- The constant in common-neighbor selection is uniform in the vertex type.
  obtain ⟨C,hC,hsel⟩ := common_dense m s K (b*B) hK (Nat.mul_pos hb hB)
  let H := C + (reserve k s+1)*(2*K^m)*C*B + reserve k s*m*(B*B) + 1
  refine ⟨H,by dsimp [H]; omega,?_⟩
  intro V inst G da c d hd hn hg P hP hi thin hcount hbig
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  have hd' : 0 < d := by dsimp [H] at hd; omega
  obtain ⟨w,_,hpin⟩ := big_fib P univ (pt · 1) univ_nonempty (fun _ _ => mem_univ _)
  let Q := fib P (pt · 1) w
  let E := Q.image ends
  let X := G.neighborFinset w
  let S := subfam Q 1 m
  let Y := S.image (pt · m)
  have hsuf (p) (hp : p ∈ Q) : seg 1 m p ∈ S := mem_image_of_mem _ hp
  have hy : Y.card ≤ (K*d)^m := by
    refine card_image_le.trans (start_bound G (Nat.mul_pos hK hd') hg ?_ w ?_)
    · intro q hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; exact walk_seg (hP _ (mem_fib.mp hp).1) (by omega)
    · intro q hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; simpa [pt_seg] using (mem_fib.mp hp).2
  have hXY : E ⊆ X ×ˢ Y := by
    intro e he; obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    refine mem_product.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_,?_⟩
    · exact (mem_fib.mp hp).2 ▸ (hP _ (mem_fib.mp hp).1 0 (by omega)).symm
    · simpa [Y,ends,pt_seg,Nat.add_comm 1 m] using mem_image_of_mem (pt · m) (hsuf p hp)
  have hmarks : Q.card ≤ E.card*B := by
    apply count_fib Q E ends B (fun p hp => mem_image_of_mem _ hp)
    intro e he; refine (count_inj (T := fib (subfam P 1 m) ends (w,e.2)) (seg 1 m) ?_ ?_).trans (thin _ _ (by omega) (by omega) _)
    · intro p hp; obtain ⟨hq,hend⟩ := mem_fib.mp hp
      exact mem_fib.mpr ⟨mem_image_of_mem _ (mem_fib.mp hq).1,Prod.ext (by simpa [ends,pt_seg] using (mem_fib.mp hq).2) (by simpa [ends,pt_seg,Nat.add_comm 1 m] using congrArg Prod.snd hend)⟩
    · intro p hp q hq he'; apply seq_ext; intro i hi; by_cases h : i = 0
      · subst i; exact congrArg Prod.fst ((mem_fib.mp hp).2.trans (mem_fib.mp hq).2.symm)
      · simpa [seg,show 1+(i-1)=i by omega] using congrFun he' ⟨i-1,by omega⟩
  have hE : d^(m+1) ≤ (b*B)*E.card := Nat.le_of_mul_le_mul_left (c := Fintype.card V) (calc
    _ ≤ b*P.card := hcount
    _ ≤ b*(Fintype.card V*Q.card) := Nat.mul_le_mul_left _ (by simpa using hpin)
    _ ≤ b*(Fintype.card V*(E.card*B)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmarks)
    _ = _ := by ac_rfl) hn
  obtain ⟨A,hA,has,T,hT,ht,hAT⟩ := hsel d (by dsimp [H] at hd; omega) X Y E hXY ((G.card_neighborFinset_eq_degree _).le.trans (hg _)) hy hE
  apply fixed_branch_core G c hm hs hd' hK hg P hP hi thin w A T has (fun x hx => (G.mem_neighborFinset _ _).mp (hA hx)) ht ((card_le_card hT).trans hy) (H := H)
  · intro x hx y hy'; obtain ⟨p,hp,he⟩ := mem_image.mp (hAT x hx y hy'); rw [← he]; exact hbig _ (mem_fib.mp hp).1
  · dsimp [H]; omega
  · dsimp [H]; omega
end
end ET.LinkProof
