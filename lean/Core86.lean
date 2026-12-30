module

public import Dual

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
theorem line1 : Bound 2 3 2 3 1 :=
  (@weighted 2 3 2 3 1 0 1 [1, 0, 0, 0] 0 0 0 0 99999 0 0
    (by decide) zeroBound zeroBound minOne
    ⟨baseBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line2 : Bound 3 3 3 3 1 :=
  (@weighted 3 3 3 3 1 0 1 [1, 0, 0, 0] 0 0 0 0 99999 0 0
    (by decide) zeroBound zeroBound minOne
    ⟨line1, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line3 : Bound 3 4 3 4 1 :=
  (Bound.flip (@weighted 4 3 4 3 1 0 1 [1, 0, 0, 0] 0 0 0 0 99999 0 0
    (by decide) zeroBound zeroBound minOne
    ⟨(Bound.flip line2), zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line4 : Bound 4 4 4 4 1 :=
  (@weighted 4 4 4 4 1 0 1 [1, 0, 0, 0, 0] 0 0 0 0 99999 0 0
    (by decide) zeroBound zeroBound minOne
    ⟨line3, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line5 : Bound 4 5 3 2 6 :=
  (Bound.flip (@weighted 5 4 2 3 6 0 1 [8, 4, 0, 0, 0] 1 4 0 0 8 1 0
    (by decide) zeroBound zeroBound minOne
    ⟨baseBound, baseBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line6 : Bound 4 5 4 5 1 :=
  (Bound.flip (@weighted 5 4 5 4 1 0 1 [1, 0, 0, 0, 0] 0 0 0 0 99999 0 0
    (by decide) zeroBound zeroBound minOne
    ⟨(Bound.flip line4), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line7 : Bound 4 6 3 3 6 :=
  (Bound.flip (@weighted 6 4 3 3 6 0 1 [6, 0, 0, 0, 0] 0 1 0 0 1 1 0
    (by decide) zeroBound zeroBound minOne
    ⟨(Bound.flip line5), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line8 : Bound 4 6 4 6 1 :=
  (Bound.flip (@weighted 6 4 6 4 1 0 1 [1, 0, 0, 0, 0] 0 0 0 0 99999 0 0
    (by decide) zeroBound zeroBound minOne
    ⟨(Bound.flip line6), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line9 : Bound 3 8 3 2 7 :=
  (Bound.flip (@weighted 8 3 2 3 7 0 1 [7, 0, 0, 0] 0 1 0 0 1 2 0
    (by decide) zeroBound zeroBound minOne
    ⟨baseBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line10 : Bound 4 7 2 4 9 :=
  (@weighted 4 7 2 4 9 0 1 [12, 9, 6, 3, 0, 0, 0, 0] 1 3 0 0 12 1 0
    (by decide) zeroBound zeroBound minOne
    ⟨baseBound, baseBound, baseBound, baseBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line11 : Bound 4 7 3 3 7 :=
  (Bound.flip (@Bound.average 3 3 7 4 6 7 (Bound.flip line7) (by decide) (by decide)))
theorem line12 : Bound 4 7 3 4 6 :=
  (Bound.flip (@weighted 7 4 4 3 6 0 1 [6, 0, 0, 0, 0] 0 1 0 0 1 1 0
    (by decide) zeroBound zeroBound minOne
    ⟨(Bound.flip line7), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line13 : Bound 4 7 4 6 2 :=
  (Bound.flip (@Bound.average 6 4 7 4 1 2 (Bound.flip line8) (by decide) (by decide)))
theorem line14 : Bound 4 8 2 3 10000 :=
  firstCap
theorem line15 : Bound 4 8 3 3 8 :=
  (Bound.flip (@Bound.average 3 3 8 4 7 8 (Bound.flip line11) (by decide) (by decide)))
theorem line16 : Bound 4 8 3 5 6 :=
  (Bound.flip (@weighted 8 4 5 3 6 0 1 [6, 0, 0, 0, 0] 0 1 0 0 1 1 0
    (by decide) zeroBound zeroBound minOne
    ⟨(Bound.flip line12), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line17 : Bound 4 8 4 6 3 :=
  (Bound.flip (@Bound.average 6 4 8 4 2 3 (Bound.flip line13) (by decide) (by decide)))
theorem line18 : Bound 5 7 2 4 12 :=
  (@Bound.average 2 4 5 7 9 12 line10 (by decide) (by decide))
theorem line19 : Bound 5 7 3 4 8 :=
  (@Bound.average 3 4 5 7 6 8 line12 (by decide) (by decide))
theorem line20 : Bound 4 9 3 3 10 :=
  (Bound.flip (@weighted 9 4 3 3 10 8 1 [0, 7, 0, 0, 0] 1 0 7 0 0 2 9
    (by decide) (Bound.flip line15) (@Bound.average 3 3 9 4 8 9 (Bound.flip line15) (by decide) (by decide)) minOne
    ⟨zeroBound, (Bound.flip line9), zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line21 : Bound 4 9 3 6 6 :=
  (Bound.flip (@weighted 9 4 6 3 6 0 1 [6, 0, 0, 0, 0] 0 1 0 0 1 1 0
    (by decide) zeroBound zeroBound minOne
    ⟨(Bound.flip line16), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line22 : Bound 4 9 4 6 4 :=
  (Bound.flip (@Bound.average 6 4 9 4 3 4 (Bound.flip line17) (by decide) (by decide)))
theorem line23 : Bound 5 8 2 3 10000 :=
  (@Bound.average 2 3 5 8 10000 10000 line14 (by decide) (by decide))
theorem line24 : Bound 5 8 2 4 14 :=
  (Bound.flip (@Bound.average 4 2 8 5 12 14 (Bound.flip line18) (by decide) (by decide)))
theorem line25 : Bound 5 8 3 4 10 :=
  (Bound.flip (@Bound.average 4 3 8 5 8 10 (Bound.flip line19) (by decide) (by decide)))
theorem line26 : Bound 6 7 3 4 10 :=
  (@Bound.average 3 4 6 7 8 10 line19 (by decide) (by decide))
theorem line27 : Bound 4 10 3 4 10 :=
  (Bound.flip (@weighted 10 4 4 3 10 0 1 [10, 0, 0, 0, 0] 0 1 0 0 1 2 0
    (by decide) zeroBound zeroBound minOne
    ⟨(Bound.flip line20), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line28 : Bound 4 10 3 7 6 :=
  (Bound.flip (@weighted 10 4 7 3 6 0 1 [6, 0, 0, 0, 0] 0 1 0 0 1 1 0
    (by decide) zeroBound zeroBound minOne
    ⟨(Bound.flip line21), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line29 : Bound 4 10 4 6 5 :=
  (Bound.flip (@Bound.average 6 4 10 4 4 5 (Bound.flip line22) (by decide) (by decide)))
theorem line30 : Bound 5 9 2 4 18 :=
  (Bound.flip (@weighted 9 5 4 2 18 14 1 [10000, 10000, 0, 0, 0, 0] 0 1 0 0 2 3 16
    (by decide) (Bound.flip line24) (@Bound.average 4 2 9 5 14 16 (Bound.flip line24) (by decide) (by decide)) minOne
    ⟨(Bound.flip line23), (Bound.flip line14), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line31 : Bound 5 9 2 6 11 :=
  (@weighted 5 9 2 6 11 0 1 [16, 12, 8, 4, 0, 0, 0, 0, 0, 0] 1 4 0 0 16 1 0
    (by decide) zeroBound zeroBound minOne
    ⟨baseBound, baseBound, baseBound, baseBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line32 : Bound 5 9 3 4 12 :=
  (Bound.flip (@Bound.average 4 3 9 5 10 12 (Bound.flip line25) (by decide) (by decide)))
theorem line33 : Bound 5 9 3 6 8 :=
  (@Bound.average 3 6 5 9 6 8 line21 (by decide) (by decide))
theorem line34 : Bound 6 8 2 6 11 :=
  (@weighted 6 8 2 6 11 0 1 [15, 10, 5, 0, 0, 0, 0, 0, 0] 0 1 0 0 2 1 0
    (by decide) zeroBound zeroBound minOne
    ⟨baseBound, baseBound, baseBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line35 : Bound 6 8 3 5 10 :=
  (Bound.flip (@weighted 8 6 5 3 10 0 1 [10, 8, 6, 0, 0, 0, 0] 1 4 0 0 12 1 0
    (by decide) zeroBound zeroBound minOne
    ⟨(Bound.flip line26), (Bound.flip line19), (Bound.flip line12), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line36 : Bound 4 11 2 6 13 :=
  (@weighted 4 11 2 6 13 0 1 [18, 15, 12, 9, 6, 3, 0, 0, 0, 0, 0, 0] 1 3 0 0 18 1 0
    (by decide) zeroBound zeroBound minOne
    ⟨baseBound, baseBound, baseBound, baseBound, baseBound, baseBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line37 : Bound 4 11 3 5 10 :=
  (Bound.flip (@weighted 11 4 5 3 10 0 1 [10, 0, 0, 0, 0] 0 1 0 0 1 2 0
    (by decide) zeroBound zeroBound minOne
    ⟨(Bound.flip line27), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line38 : Bound 4 11 3 7 7 :=
  (Bound.flip (@Bound.average 7 3 11 4 6 7 (Bound.flip line28) (by decide) (by decide)))
theorem line39 : Bound 4 11 4 6 6 :=
  (Bound.flip (@Bound.average 6 4 11 4 5 6 (Bound.flip line29) (by decide) (by decide)))
theorem line40 : Bound 5 10 2 4 20 :=
  (Bound.flip (@Bound.average 4 2 10 5 18 20 (Bound.flip line30) (by decide) (by decide)))
theorem line41 : Bound 5 10 2 6 14 :=
  (@weighted 5 10 2 6 14 0 1 [20, 16, 12, 8, 4, 0, 0, 0, 0, 0, 0] 0 1 0 0 3 1 13
    (by decide) zeroBound (Bound.flip (@Bound.average 6 2 10 5 11 13 (Bound.flip line31) (by decide) (by decide))) minOne
    ⟨baseBound, baseBound, baseBound, baseBound, baseBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line42 : Bound 5 10 3 4 14 :=
  (Bound.flip (@Bound.average 4 3 10 5 12 14 (Bound.flip line32) (by decide) (by decide)))
theorem line43 : Bound 6 9 2 6 14 :=
  (@Bound.average 2 6 6 9 11 14 line31 (by decide) (by decide))
theorem line44 : Bound 6 9 3 5 12 :=
  (Bound.flip (@Bound.average 5 3 9 6 10 12 (Bound.flip line35) (by decide) (by decide)))
theorem line45 : Bound 6 9 3 6 10 :=
  (@Bound.average 3 6 6 9 8 10 line33 (by decide) (by decide))
theorem line46 : Bound 4 12 3 6 10 :=
  (Bound.flip (@weighted 12 4 6 3 10 0 1 [10, 0, 0, 0, 0] 0 1 0 0 1 2 0
    (by decide) zeroBound zeroBound minOne
    ⟨(Bound.flip line37), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line47 : Bound 4 12 4 6 7 :=
  (Bound.flip (@Bound.average 6 4 12 4 6 7 (Bound.flip line39) (by decide) (by decide)))
theorem line48 : Bound 5 11 2 6 17 :=
  (@Bound.average 2 6 5 11 13 17 line36 (by decide) (by decide))
theorem line49 : Bound 5 11 3 5 13 :=
  (@Bound.average 3 5 5 11 10 13 line37 (by decide) (by decide))
theorem line50 : Bound 5 11 3 7 9 :=
  (@Bound.average 3 7 5 11 7 9 line38 (by decide) (by decide))
theorem line51 : Bound 6 10 3 4 18 :=
  (@weighted 6 10 3 4 18 14 1 [20, 18, 14, 12, 0, 0, 0, 0, 0, 0, 0] 1 0 0 0 12 1 17
    (by decide) line42 (@Bound.average 3 4 6 10 14 17 line42 (by decide) (by decide)) minOne
    ⟨line40, line30, line24, line18, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line52 : Bound 6 10 3 5 14 :=
  (Bound.flip (@Bound.average 5 3 10 6 12 14 (Bound.flip line44) (by decide) (by decide)))
theorem line53 : Bound 6 10 3 6 12 :=
  (Bound.flip (@Bound.average 6 3 10 6 10 12 (Bound.flip line45) (by decide) (by decide)))
theorem line54 : Bound 7 9 2 6 17 :=
  (@Bound.average 2 6 7 9 14 17 line43 (by decide) (by decide))
theorem line55 : Bound 7 9 3 6 12 :=
  (@Bound.average 3 6 7 9 10 12 line45 (by decide) (by decide))
theorem line56 : Bound 4 13 3 7 10 :=
  (Bound.flip (@weighted 13 4 7 3 10 0 1 [10, 0, 0, 0, 0] 0 1 0 0 1 2 0
    (by decide) zeroBound zeroBound minOne
    ⟨(Bound.flip line46), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line57 : Bound 4 13 4 6 8 :=
  (Bound.flip (@Bound.average 6 4 13 4 7 8 (Bound.flip line47) (by decide) (by decide)))
theorem line58 : Bound 5 12 3 6 13 :=
  (@Bound.average 3 6 5 12 10 13 line46 (by decide) (by decide))
theorem line59 : Bound 6 11 2 6 21 :=
  (@Bound.average 2 6 6 11 17 21 line48 (by decide) (by decide))
theorem line60 : Bound 6 11 2 8 13 :=
  (@weighted 6 11 2 8 13 0 1 [20, 15, 10, 5, 0, 0, 0, 0, 0, 0, 0, 0] 1 5 0 0 20 1 0
    (by decide) zeroBound zeroBound minOne
    ⟨baseBound, baseBound, baseBound, baseBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line61 : Bound 6 11 3 5 17 :=
  (Bound.flip (@weighted 11 6 5 3 17 14 1 [18, 14, 10, 0, 0, 0, 0] 1 4 0 0 18 2 16
    (by decide) (Bound.flip line52) (@Bound.average 5 3 11 6 14 16 (Bound.flip line52) (by decide) (by decide)) minOne
    ⟨(Bound.flip line51), (Bound.flip line42), (Bound.flip line27), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line62 : Bound 6 11 3 6 14 :=
  (Bound.flip (@Bound.average 6 3 11 6 12 14 (Bound.flip line53) (by decide) (by decide)))
theorem line63 : Bound 6 11 3 7 11 :=
  (@Bound.average 3 7 6 11 9 11 line50 (by decide) (by decide))
theorem line64 : Bound 7 10 3 6 15 :=
  (@weighted 7 10 3 6 15 12 1 [0, 14, 11, 0, 0, 0, 0, 0, 0, 0, 0] 1 0 6 1 0 1 14
    (by decide) line53 (@Bound.average 3 6 7 10 12 14 line53 (by decide) (by decide)) minOne
    ⟨zeroBound, line43, line34, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line65 : Bound 7 10 3 7 12 :=
  (Bound.flip (@weighted 10 7 7 3 12 0 1 [12, 10, 8, 6, 0, 0, 0, 0] 1 4 0 0 14 1 0
    (by decide) zeroBound zeroBound minOne
    ⟨(Bound.flip line55), (Bound.flip line45), (Bound.flip line33), (Bound.flip line21), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line66 : Bound 8 9 2 6 20 :=
  (@Bound.average 2 6 8 9 17 20 line54 (by decide) (by decide))
theorem line67 : Bound 5 13 3 6 15 :=
  (Bound.flip (@Bound.average 6 3 13 5 13 15 (Bound.flip line58) (by decide) (by decide)))
theorem line68 : Bound 5 13 3 7 13 :=
  (@Bound.average 3 7 5 13 10 13 line56 (by decide) (by decide))
theorem line69 : Bound 5 13 4 6 10 :=
  (@Bound.average 4 6 5 13 8 10 line57 (by decide) (by decide))
theorem line70 : Bound 6 12 2 8 17 :=
  (@weighted 6 12 2 8 17 0 1 [25, 20, 15, 10, 5, 0, 0, 0, 0, 0, 0, 0, 0] 0 1 0 0 3 1 15
    (by decide) zeroBound (Bound.flip (@Bound.average 8 2 12 6 13 15 (Bound.flip line60) (by decide) (by decide))) minOne
    ⟨baseBound, baseBound, baseBound, baseBound, baseBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line71 : Bound 6 12 3 6 16 :=
  (@Bound.average 3 6 6 12 13 16 line58 (by decide) (by decide))
theorem line72 : Bound 7 11 2 6 25 :=
  (@Bound.average 2 6 7 11 21 25 line59 (by decide) (by decide))
theorem line73 : Bound 7 11 2 8 16 :=
  (@Bound.average 2 8 7 11 13 16 line60 (by decide) (by decide))
theorem line74 : Bound 7 11 3 5 20 :=
  (@Bound.average 3 5 7 11 17 20 line61 (by decide) (by decide))
theorem line75 : Bound 7 11 3 6 17 :=
  (@Bound.average 3 6 7 11 14 17 line62 (by decide) (by decide))
theorem line76 : Bound 7 11 3 7 14 :=
  (Bound.flip (@Bound.average 7 3 11 7 12 14 (Bound.flip line65) (by decide) (by decide)))
theorem line77 : Bound 8 10 3 6 18 :=
  (@Bound.average 3 6 8 10 15 18 line64 (by decide) (by decide))
theorem line78 : Bound 8 10 3 7 14 :=
  (@Bound.average 3 7 8 10 12 14 line65 (by decide) (by decide))
theorem line79 : Bound 9 9 2 6 23 :=
  (@Bound.average 2 6 9 9 20 23 line66 (by decide) (by decide))
theorem line80 : Bound 6 13 3 6 19 :=
  (@weighted 6 13 3 6 19 15 1 [0, 0, 17, 14, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 0 7 7 0 1 18
    (by decide) line67 (@Bound.average 3 6 6 13 15 18 line67 (by decide) (by decide)) minOne
    ⟨zeroBound, zeroBound, line48, line41, line31, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line81 : Bound 6 13 3 7 16 :=
  (@Bound.average 3 7 6 13 13 16 line68 (by decide) (by decide))
theorem line82 : Bound 6 13 4 6 12 :=
  (@Bound.average 4 6 6 13 10 12 line69 (by decide) (by decide))
theorem line83 : Bound 7 12 3 6 20 :=
  (Bound.flip (@weighted 12 7 6 3 20 17 1 [20, 17, 13, 10, 0, 0, 0, 0] 1 4 0 0 21 2 19
    (by decide) (Bound.flip line75) (@Bound.average 6 3 12 7 17 19 (Bound.flip line75) (by decide) (by decide)) minOne
    ⟨(Bound.flip line74), (Bound.flip line61), (Bound.flip line49), (Bound.flip line37), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line84 : Bound 8 11 2 6 29 :=
  (@Bound.average 2 6 8 11 25 29 line72 (by decide) (by decide))
theorem line85 : Bound 8 11 2 8 19 :=
  (@Bound.average 2 8 8 11 16 19 line73 (by decide) (by decide))
theorem line86 : Bound 8 11 3 6 20 :=
  (@Bound.average 3 6 8 11 17 20 line75 (by decide) (by decide))
theorem line87 : Bound 8 11 3 7 17 :=
  (Bound.flip (@weighted 11 8 7 3 17 14 1 [18, 15, 12, 0, 0, 0, 0, 0, 0] 1 3 0 0 18 2 16
    (by decide) (Bound.flip line78) (@Bound.average 7 3 11 8 14 16 (Bound.flip line78) (by decide) (by decide)) minOne
    ⟨(Bound.flip line77), (Bound.flip line64), (Bound.flip line53), zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line88 : Bound 8 11 4 7 13 :=
  (@weighted 8 11 4 7 13 0 1 [14, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 0 1 0 0 2 1 0
    (by decide) zeroBound zeroBound minOne
    ⟨line76, line65, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line89 : Bound 9 10 2 7 22 :=
  (Bound.flip (@weighted 10 9 7 2 22 0 2 [23, 20, 17, 14, 11, 0, 0, 0, 0, 0] 1 6 0 0 29 2 0
    (by decide) zeroBound zeroBound (@minTwo 10 9 7 2 22 24 (by decide) baseBound (by decide))
    ⟨(Bound.flip line79), (Bound.flip line66), (Bound.flip line54), (Bound.flip line43), (Bound.flip line31), zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line90 : Bound 9 10 3 6 21 :=
  (@Bound.average 3 6 9 10 18 21 line77 (by decide) (by decide))
theorem line91 : Bound 6 14 3 8 16 :=
  (Bound.flip (@weighted 14 6 8 3 16 0 1 [16, 13, 10, 0, 0, 0, 0] 1 7 0 0 20 2 0
    (by decide) zeroBound zeroBound minOne
    ⟨(Bound.flip line81), (Bound.flip line68), (Bound.flip line56), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line92 : Bound 6 14 4 7 12 :=
  (Bound.flip (@weighted 14 6 7 4 12 0 1 [12, 10, 8, 0, 0, 0, 0] 0 1 0 0 1 1 0
    (by decide) zeroBound zeroBound minOne
    ⟨(Bound.flip line82), (Bound.flip line69), (Bound.flip line57), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line93 : Bound 7 13 3 6 23 :=
  (@Bound.average 3 6 7 13 19 23 line80 (by decide) (by decide))
theorem line94 : Bound 7 13 4 6 17 :=
  (@weighted 7 13 4 6 17 12 1 [19, 16, 14, 12, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 2 0 0 18 1 14
    (by decide) line82 (@Bound.average 4 6 7 13 12 14 line82 (by decide) (by decide)) minOne
    ⟨line80, line71, line62, line53, line45, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line95 : Bound 8 12 3 6 23 :=
  (@Bound.average 3 6 8 12 20 23 line83 (by decide) (by decide))
theorem line96 : Bound 8 12 3 7 20 :=
  (Bound.flip (@weighted 12 8 7 3 20 17 1 [20, 17, 14, 0, 0, 0, 0, 0, 0] 1 3 0 0 20 2 19
    (by decide) (Bound.flip line87) (@Bound.average 7 3 12 8 17 19 (Bound.flip line87) (by decide) (by decide)) minOne
    ⟨(Bound.flip line86), (Bound.flip line75), (Bound.flip line62), zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line97 : Bound 8 12 4 7 15 :=
  (Bound.flip (@Bound.average 7 4 12 8 13 15 (Bound.flip line88) (by decide) (by decide)))
theorem line98 : Bound 9 11 2 6 33 :=
  (@Bound.average 2 6 9 11 29 33 line84 (by decide) (by decide))
theorem line99 : Bound 9 11 2 7 26 :=
  (@weighted 9 11 2 7 26 0 1 [40, 32, 24, 16, 8, 0, 0, 0, 0, 0, 0, 0] 0 1 0 0 3 2 25
    (by decide) zeroBound (Bound.flip (@Bound.average 7 2 11 9 22 25 (Bound.flip line89) (by decide) (by decide))) minOne
    ⟨baseBound, baseBound, baseBound, baseBound, baseBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line100 : Bound 9 11 2 8 22 :=
  (@Bound.average 2 8 9 11 19 22 line85 (by decide) (by decide))
theorem line101 : Bound 9 11 3 6 24 :=
  (Bound.flip (@Bound.average 6 3 11 9 21 24 (Bound.flip line90) (by decide) (by decide)))
theorem line102 : Bound 9 11 3 7 20 :=
  (@Bound.average 3 7 9 11 17 20 line87 (by decide) (by decide))
theorem line103 : Bound 10 10 2 7 25 :=
  (@Bound.average 2 7 10 10 22 25 line89 (by decide) (by decide))
theorem line104 : Bound 10 10 3 6 24 :=
  (@Bound.average 3 6 10 10 21 24 line90 (by decide) (by decide))
theorem line105 : Bound 6 15 3 8 18 :=
  (Bound.flip (@Bound.average 8 3 15 6 16 18 (Bound.flip line91) (by decide) (by decide)))
theorem line106 : Bound 7 14 4 7 14 :=
  (@Bound.average 4 7 7 14 12 14 line92 (by decide) (by decide))
theorem line107 : Bound 8 13 3 6 27 :=
  (@Bound.average 3 6 8 13 23 27 line93 (by decide) (by decide))
theorem line108 : Bound 8 13 3 7 22 :=
  (Bound.flip (@Bound.average 7 3 13 8 20 22 (Bound.flip line96) (by decide) (by decide)))
theorem line109 : Bound 8 13 4 6 21 :=
  (@weighted 8 13 4 6 21 17 1 [23, 20, 17, 15, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 2 0 0 21 1 20
    (by decide) line94 (@Bound.average 4 6 8 13 17 20 line94 (by decide) (by decide)) minOne
    ⟨line93, line83, line75, line64, line55, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line110 : Bound 8 13 4 7 17 :=
  (Bound.flip (@Bound.average 7 4 13 8 15 17 (Bound.flip line97) (by decide) (by decide)))
theorem line111 : Bound 9 12 2 7 32 :=
  (Bound.flip (@weighted 12 9 7 2 32 26 1 [33, 29, 25, 21, 17, 13, 0, 0, 0, 0] 1 4 0 0 33 3 29
    (by decide) (Bound.flip line99) (@Bound.average 7 2 12 9 26 29 (Bound.flip line99) (by decide) (by decide)) minOne
    ⟨(Bound.flip line98), (Bound.flip line84), (Bound.flip line72), (Bound.flip line59), (Bound.flip line48), (Bound.flip line36), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line112 : Bound 9 12 3 6 27 :=
  (Bound.flip (@Bound.average 6 3 12 9 24 27 (Bound.flip line101) (by decide) (by decide)))
theorem line113 : Bound 9 12 3 7 23 :=
  (@Bound.average 3 7 9 12 20 23 line96 (by decide) (by decide))
theorem line114 : Bound 10 11 2 8 25 :=
  (@Bound.average 2 8 10 11 22 25 line100 (by decide) (by decide))
theorem line115 : Bound 10 11 3 6 27 :=
  (@Bound.average 3 6 10 11 24 27 line101 (by decide) (by decide))
theorem line116 : Bound 10 11 3 7 23 :=
  (@Bound.average 3 7 10 11 20 23 line102 (by decide) (by decide))
theorem line117 : Bound 10 11 6 3 27 :=
  (Bound.flip (@Bound.average 3 6 11 10 24 27 line104 (by decide) (by decide)))
theorem line118 : Bound 10 11 7 2 28 :=
  (Bound.flip (@Bound.average 2 7 11 10 25 28 line103 (by decide) (by decide)))
theorem line119 : Bound 7 15 3 8 22 :=
  (@weighted 7 15 3 8 22 18 1 [0, 0, 0, 17, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 0 17 34 0 1 21
    (by decide) line105 (@Bound.average 3 8 7 15 18 21 line105 (by decide) (by decide)) minOne
    ⟨zeroBound, zeroBound, zeroBound, line70, line60, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line120 : Bound 8 14 4 7 19 :=
  (Bound.flip (@Bound.average 7 4 14 8 17 19 (Bound.flip line110) (by decide) (by decide)))
theorem line121 : Bound 9 13 2 7 36 :=
  (@weighted 9 13 2 7 36 0 1 [56, 48, 40, 32, 24, 16, 8, 0, 0, 0, 0, 0, 0, 0] 1 8 0 0 56 2 35
    (by decide) zeroBound (Bound.flip (@Bound.average 7 2 13 9 32 35 (Bound.flip line111) (by decide) (by decide))) minOne
    ⟨baseBound, baseBound, baseBound, baseBound, baseBound, baseBound, baseBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line122 : Bound 9 13 3 6 31 :=
  (@Bound.average 3 6 9 13 27 31 line107 (by decide) (by decide))
theorem line123 : Bound 9 13 3 7 26 :=
  (Bound.flip (@weighted 13 9 7 3 26 23 1 [27, 23, 20, 16, 13, 10, 0, 0, 0, 0] 1 0 0 0 20 2 25
    (by decide) (Bound.flip line113) (@Bound.average 7 3 13 9 23 25 (Bound.flip line113) (by decide) (by decide)) minOne
    ⟨(Bound.flip line112), (Bound.flip line95), (Bound.flip line83), (Bound.flip line71), (Bound.flip line58), (Bound.flip line46), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line124 : Bound 9 13 4 6 24 :=
  (@Bound.average 4 6 9 13 21 24 line109 (by decide) (by decide))
theorem line125 : Bound 9 13 4 7 21 :=
  (@weighted 9 13 4 7 21 17 1 [22, 20, 17, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 3 0 0 23 1 20
    (by decide) line110 (@Bound.average 4 7 9 13 17 20 line110 (by decide) (by decide)) minOne
    ⟨line108, line96, line87, line78, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line126 : Bound 10 12 3 6 31 :=
  (@weighted 10 12 3 6 31 27 1 [0, 33, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 0 23 46 0 2 30
    (by decide) line112 (@Bound.average 3 6 10 12 27 30 line112 (by decide) (by decide)) minOne
    ⟨zeroBound, line98, zeroBound, line79, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line127 : Bound 10 12 3 7 26 :=
  (@Bound.average 3 7 10 12 23 26 line113 (by decide) (by decide))
theorem line128 : Bound 11 11 2 8 28 :=
  (@Bound.average 2 8 11 11 25 28 line114 (by decide) (by decide))
theorem line129 : Bound 11 11 3 6 30 :=
  (@Bound.average 3 6 11 11 27 30 line115 (by decide) (by decide))
theorem line130 : Bound 11 11 3 7 26 :=
  (@Bound.average 3 7 11 11 23 26 line116 (by decide) (by decide))
theorem line131 : Bound 8 15 3 8 26 :=
  (@Bound.average 3 8 8 15 22 26 line119 (by decide) (by decide))
theorem line132 : Bound 9 14 4 7 23 :=
  (Bound.flip (@Bound.average 7 4 14 9 21 23 (Bound.flip line125) (by decide) (by decide)))
theorem line133 : Bound 10 13 3 6 35 :=
  (@Bound.average 3 6 10 13 31 35 line122 (by decide) (by decide))
theorem line134 : Bound 10 13 3 7 30 :=
  (@weighted 10 13 3 7 30 26 1 [36, 32, 26, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 4 0 0 34 2 29
    (by decide) line123 (@Bound.average 3 7 10 13 26 29 line123 (by decide) (by decide)) minOne
    ⟨line121, line111, line99, line89, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line135 : Bound 10 13 4 6 28 :=
  (@weighted 10 13 4 6 28 24 1 [31, 27, 24, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 2 0 0 27 2 27
    (by decide) line124 (@Bound.average 4 6 10 13 24 27 line124 (by decide) (by decide)) minOne
    ⟨line122, line112, line101, line90, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line136 : Bound 10 13 4 7 24 :=
  (@Bound.average 4 7 10 13 21 24 line125 (by decide) (by decide))
theorem line137 : Bound 11 12 3 6 35 :=
  (@Bound.average 3 6 11 12 31 35 line126 (by decide) (by decide))
theorem line138 : Bound 11 12 3 7 29 :=
  (@Bound.average 3 7 11 12 26 29 line127 (by decide) (by decide))
theorem line139 : Bound 11 12 6 3 33 :=
  (Bound.flip (@Bound.average 3 6 12 11 30 33 line129 (by decide) (by decide)))
theorem line140 : Bound 11 12 7 3 29 :=
  (Bound.flip (@Bound.average 3 7 12 11 26 29 line130 (by decide) (by decide)))
theorem line141 : Bound 11 12 8 2 31 :=
  (Bound.flip (@Bound.average 2 8 12 11 28 31 line128 (by decide) (by decide)))
theorem line142 : Bound 9 15 3 8 30 :=
  (@Bound.average 3 8 9 15 26 30 line131 (by decide) (by decide))
theorem line143 : Bound 10 14 4 7 27 :=
  (Bound.flip (@weighted 14 10 7 4 27 24 1 [28, 24, 21, 17, 12, 10, 8, 0, 0, 0, 0] 1 1 0 0 23 2 26
    (by decide) (Bound.flip line136) (@Bound.average 7 4 14 10 24 26 (Bound.flip line136) (by decide) (by decide)) minOne
    ⟨(Bound.flip line135), (Bound.flip line124), (Bound.flip line109), (Bound.flip line94), (Bound.flip line82), (Bound.flip line69), (Bound.flip line57), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line144 : Bound 11 13 3 6 39 :=
  (@Bound.average 3 6 11 13 35 39 line133 (by decide) (by decide))
theorem line145 : Bound 11 13 3 7 33 :=
  (@Bound.average 3 7 11 13 30 33 line134 (by decide) (by decide))
theorem line146 : Bound 11 13 4 6 32 :=
  (@weighted 11 13 4 6 32 28 1 [35, 31, 27, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 1 0 0 27 2 31
    (by decide) line135 (@Bound.average 4 6 11 13 28 31 line135 (by decide) (by decide)) minOne
    ⟨line133, line126, line115, line104, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line147 : Bound 11 13 7 3 32 :=
  (Bound.flip (@Bound.average 3 7 13 11 29 32 (Bound.flip line140) (by decide) (by decide)))
theorem line148 : Bound 12 12 3 7 33 :=
  (Bound.flip (@weighted 12 12 7 3 33 29 1 [33, 30, 27, 24, 20, 17, 14, 0, 0, 0, 0, 0, 0] 1 3 0 0 33 2 32
    (by decide) line140 (@Bound.average 7 3 12 12 29 32 line140 (by decide) (by decide)) minOne
    ⟨line139, (Bound.flip line129), (Bound.flip line115), (Bound.flip line101), (Bound.flip line86), (Bound.flip line75), (Bound.flip line62), zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line149 : Bound 12 12 3 8 28 :=
  (Bound.flip (@weighted 12 12 8 3 28 0 1 [29, 26, 23, 20, 17, 14, 11, 9, 7, 0, 0, 0, 0] 3 10 0 0 88 2 0
    (by decide) zeroBound zeroBound minOne
    ⟨line140, (Bound.flip line130), (Bound.flip line116), (Bound.flip line102), (Bound.flip line87), (Bound.flip line76), (Bound.flip line63), (Bound.flip line50), (Bound.flip line38), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line150 : Bound 10 15 3 8 34 :=
  (@Bound.average 3 8 10 15 30 34 line142 (by decide) (by decide))
theorem line151 : Bound 11 14 4 7 30 :=
  (@Bound.average 4 7 11 14 27 30 line143 (by decide) (by decide))
theorem line152 : Bound 11 14 7 3 35 :=
  (Bound.flip (@Bound.average 3 7 14 11 32 35 (Bound.flip line147) (by decide) (by decide)))
theorem line153 : Bound 12 13 3 6 43 :=
  (@Bound.average 3 6 12 13 39 43 line144 (by decide) (by decide))
theorem line154 : Bound 12 13 3 7 37 :=
  (@weighted 12 13 3 7 37 33 1 [0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 0 28 56 0 2 36
    (by decide) line145 (@Bound.average 3 7 12 13 33 36 line145 (by decide) (by decide)) minOne
    ⟨zeroBound, zeroBound, zeroBound, (Bound.flip line118), zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line155 : Bound 12 13 3 8 32 :=
  (Bound.flip (@weighted 13 12 8 3 32 28 1 [33, 29, 26, 23, 20, 0, 0, 0, 0, 0, 0, 0, 0] 1 3 0 0 32 2 31
    (by decide) (Bound.flip line149) (@Bound.average 8 3 13 12 28 31 (Bound.flip line149) (by decide) (by decide)) minOne
    ⟨(Bound.flip line148), (Bound.flip line138), (Bound.flip line127), (Bound.flip line113), (Bound.flip line96), zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line156 : Bound 12 13 4 6 36 :=
  (@weighted 12 13 4 6 36 32 1 [39, 35, 30, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 0 0 0 27 2 35
    (by decide) line146 (@Bound.average 4 6 12 13 32 35 line146 (by decide) (by decide)) minOne
    ⟨line144, line137, line129, (Bound.flip line117), zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line157 : Bound 12 13 7 3 36 :=
  (Bound.flip (@Bound.average 3 7 13 12 33 36 line148 (by decide) (by decide)))
theorem line158 : Bound 11 15 3 8 38 :=
  (@Bound.average 3 8 11 15 34 38 line150 (by decide) (by decide))
theorem line159 : Bound 12 14 3 8 36 :=
  (Bound.flip (@weighted 14 12 8 3 36 32 1 [37, 33, 30, 26, 22, 0, 16, 13, 10, 0, 0, 0, 0] 2 7 0 0 73 2 35
    (by decide) (Bound.flip line155) (@Bound.average 8 3 14 12 32 35 (Bound.flip line155) (by decide) (by decide)) minOne
    ⟨(Bound.flip line154), (Bound.flip line145), (Bound.flip line134), (Bound.flip line123), (Bound.flip line108), zeroBound, (Bound.flip line81), (Bound.flip line68), (Bound.flip line56), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line160 : Bound 12 14 4 7 34 :=
  (Bound.flip (@weighted 14 12 7 4 34 0 1 [36, 32, 28, 24, 21, 17, 12, 10, 8, 0, 0, 0, 0] 1 4 0 0 36 2 33
    (by decide) zeroBound (Bound.flip (@Bound.average 4 7 12 14 30 33 line151 (by decide) (by decide))) minOne
    ⟨(Bound.flip line156), (Bound.flip line146), (Bound.flip line135), (Bound.flip line124), (Bound.flip line109), (Bound.flip line94), (Bound.flip line82), (Bound.flip line69), (Bound.flip line57), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line161 : Bound 12 14 7 3 39 :=
  (@Bound.average 7 3 12 14 35 39 line152 (by decide) (by decide))
theorem line162 : Bound 12 14 8 3 34 :=
  (@weighted 12 14 8 3 34 0 1 [35, 32, 29, 26, 23, 20, 17, 14, 11, 9, 7, 0, 0, 0, 0] 4 13 0 0 141 2 0
    (by decide) zeroBound zeroBound minOne
    ⟨line152, line147, line140, (Bound.flip line130), (Bound.flip line116), (Bound.flip line102), (Bound.flip line87), (Bound.flip line76), (Bound.flip line63), (Bound.flip line50), (Bound.flip line38), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line163 : Bound 13 13 3 6 47 :=
  (@Bound.average 3 6 13 13 43 47 line153 (by decide) (by decide))
theorem line164 : Bound 13 13 3 7 41 :=
  (@Bound.average 3 7 13 13 37 41 line154 (by decide) (by decide))
theorem line165 : Bound 13 13 4 6 39 :=
  (@Bound.average 4 6 13 13 36 39 line156 (by decide) (by decide))
theorem line166 : Bound 12 15 3 8 42 :=
  (@Bound.average 3 8 12 15 38 42 line158 (by decide) (by decide))
theorem line167 : Bound 12 15 7 3 42 :=
  (Bound.flip (@Bound.average 3 7 15 12 39 42 (Bound.flip line161) (by decide) (by decide)))
theorem line168 : Bound 12 15 8 3 37 :=
  (Bound.flip (@Bound.average 3 8 15 12 34 37 (Bound.flip line162) (by decide) (by decide)))
theorem line169 : Bound 13 14 3 8 40 :=
  (@weighted 13 14 3 8 40 36 1 [0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 0 31 62 0 2 39
    (by decide) line159 (@Bound.average 3 8 13 14 36 39 line159 (by decide) (by decide)) minOne
    ⟨zeroBound, zeroBound, zeroBound, (Bound.flip line141), zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line170 : Bound 13 14 4 7 38 :=
  (Bound.flip (@weighted 14 13 7 4 38 0 1 [39, 36, 32, 28, 24, 21, 17, 12, 10, 8, 0, 0, 0, 0] 1 4 0 0 40 2 37
    (by decide) zeroBound (Bound.flip (@Bound.average 4 7 13 14 34 37 line160 (by decide) (by decide))) minOne
    ⟨(Bound.flip line165), (Bound.flip line156), (Bound.flip line146), (Bound.flip line135), (Bound.flip line124), (Bound.flip line109), (Bound.flip line94), (Bound.flip line82), (Bound.flip line69), (Bound.flip line57), zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line171 : Bound 13 14 6 3 51 :=
  (Bound.flip (@Bound.average 3 6 14 13 47 51 line163 (by decide) (by decide)))
theorem line172 : Bound 13 14 7 3 45 :=
  (Bound.flip (@Bound.average 3 7 14 13 41 45 line164 (by decide) (by decide)))
theorem line173 : Bound 12 16 7 3 45 :=
  (Bound.flip (@Bound.average 3 7 16 12 42 45 (Bound.flip line167) (by decide) (by decide)))
theorem line174 : Bound 12 16 8 3 40 :=
  (Bound.flip (@Bound.average 3 8 16 12 37 40 (Bound.flip line168) (by decide) (by decide)))
theorem line175 : Bound 13 15 3 8 46 :=
  (@Bound.average 3 8 13 15 42 46 line166 (by decide) (by decide))
theorem line176 : Bound 13 15 8 3 41 :=
  (@Bound.average 8 3 13 15 37 41 line168 (by decide) (by decide))
theorem line177 : Bound 14 14 3 7 50 :=
  (Bound.flip (@weighted 14 14 7 3 50 45 1 [51, 47, 43, 39, 35, 31, 27, 23, 19, 15, 0, 0, 0, 0, 0] 1 4 0 0 51 3 49
    (by decide) line172 (@Bound.average 7 3 14 14 45 49 line172 (by decide) (by decide)) minOne
    ⟨line171, (Bound.flip line163), (Bound.flip line153), (Bound.flip line144), (Bound.flip line133), (Bound.flip line122), (Bound.flip line107), (Bound.flip line93), (Bound.flip line80), (Bound.flip line67), zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line178 : Bound 14 14 3 8 44 :=
  (@Bound.average 3 8 14 14 40 44 line169 (by decide) (by decide))
theorem line179 : Bound 14 14 4 7 41 :=
  (@Bound.average 4 7 14 14 38 41 line170 (by decide) (by decide))
theorem line180 : Bound 12 17 8 3 43 :=
  (Bound.flip (@Bound.average 3 8 17 12 40 43 (Bound.flip line174) (by decide) (by decide)))
theorem line181 : Bound 13 16 8 3 45 :=
  (@weighted 13 16 8 3 45 40 1 [45, 42, 39, 36, 33, 29, 26, 23, 20, 0, 0, 0, 0, 0, 0, 0, 0] 1 3 0 0 45 2 44
    (by decide) line174 (@Bound.average 8 3 13 16 40 44 line174 (by decide) (by decide)) minOne
    ⟨line173, line167, line161, line157, (Bound.flip line148), (Bound.flip line138), (Bound.flip line127), (Bound.flip line113), (Bound.flip line96), zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel))
theorem line182 : Bound 14 15 3 8 50 :=
  (@Bound.average 3 8 14 15 46 50 line175 (by decide) (by decide))
theorem line183 : Bound 14 15 7 4 45 :=
  (Bound.flip (@weighted 15 14 4 7 45 41 1 [50, 45, 39, 35, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 0 0 0 35 3 44
    (by decide) line179 (@Bound.average 4 7 15 14 41 44 line179 (by decide) (by decide)) minOne
    ⟨line177, (Bound.flip line172), (Bound.flip line161), (Bound.flip line152), zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line184 : Bound 14 15 8 3 48 :=
  (Bound.flip (@Bound.average 3 8 15 14 44 48 line178 (by decide) (by decide)))
theorem line185 : Bound 12 18 8 3 46 :=
  (Bound.flip (@Bound.average 3 8 18 12 43 46 (Bound.flip line180) (by decide) (by decide)))
theorem line186 : Bound 14 16 8 3 52 :=
  (Bound.flip (@Bound.average 3 8 16 14 48 52 (Bound.flip line184) (by decide) (by decide)))
theorem line187 : Bound 15 15 3 8 54 :=
  (@Bound.average 3 8 15 15 50 54 line182 (by decide) (by decide))
theorem line188 : Bound 15 15 4 8 43 :=
  (Bound.flip (@weighted 15 15 8 4 43 0 2 [45, 41, 38, 34, 30, 27, 23, 19, 14, 12, 0, 0, 0, 0, 0, 0] 4 19 0 0 190 2 0
    (by decide) zeroBound zeroBound (@minTwo 15 15 8 4 43 44 (by decide) line178 (by decide))
    ⟨line183, (Bound.flip line179), (Bound.flip line170), (Bound.flip line160), (Bound.flip line151), (Bound.flip line143), (Bound.flip line132), (Bound.flip line120), (Bound.flip line106), (Bound.flip line92), zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line189 : Bound 15 16 8 3 58 :=
  (Bound.flip (@Bound.average 3 8 16 15 54 58 line187 (by decide) (by decide)))
theorem line190 : Bound 15 16 8 4 47 :=
  (Bound.flip (@weighted 16 15 4 8 47 43 1 [54, 48, 41, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 2 0 0 43 3 46
    (by decide) line188 (@Bound.average 4 8 16 15 43 46 line188 (by decide) (by decide)) minOne
    ⟨line187, (Bound.flip line184), (Bound.flip line176), (Bound.flip line168), zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line191 : Bound 15 17 8 4 51 :=
  (Bound.flip (@weighted 17 15 4 8 51 47 1 [58, 52, 45, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 1 0 0 43 3 50
    (by decide) (Bound.flip line190) (@Bound.average 4 8 17 15 47 50 (Bound.flip line190) (by decide) (by decide)) minOne
    ⟨(Bound.flip line189), (Bound.flip line186), (Bound.flip line181), (Bound.flip line174), zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line192 : Bound 15 18 8 4 54 :=
  (Bound.flip (@Bound.average 4 8 18 15 51 54 (Bound.flip line191) (by decide) (by decide)))
theorem line193 : Bound 15 19 8 4 58 :=
  (Bound.flip (@weighted 19 15 4 8 58 54 1 [0, 0, 0, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 1 0 46 92 0 3 57
    (by decide) (Bound.flip line192) (@Bound.average 4 8 19 15 54 57 (Bound.flip line192) (by decide) (by decide)) minOne
    ⟨zeroBound, zeroBound, zeroBound, (Bound.flip line185), zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, zeroBound, True.intro⟩ (by decide +kernel) (by decide +kernel)))
theorem line194 : Bound 15 20 8 4 62 :=
  (Bound.flip (@Bound.average 4 8 20 15 58 62 (Bound.flip line193) (by decide) (by decide)))
theorem line195 : Bound 15 21 8 4 66 :=
  (Bound.flip (@Bound.average 4 8 21 15 62 66 (Bound.flip line194) (by decide) (by decide)))
theorem line196 : Bound 15 22 8 4 70 :=
  (Bound.flip (@Bound.average 4 8 22 15 66 70 (Bound.flip line195) (by decide) (by decide)))
theorem line197 : Bound 15 23 8 4 74 :=
  (Bound.flip (@Bound.average 4 8 23 15 70 74 (Bound.flip line196) (by decide) (by decide)))
theorem line198 : Bound 15 24 8 4 78 :=
  (Bound.flip (@Bound.average 4 8 24 15 74 78 (Bound.flip line197) (by decide) (by decide)))
theorem line199 : Bound 15 25 8 4 82 :=
  (Bound.flip (@Bound.average 4 8 25 15 78 82 (Bound.flip line198) (by decide) (by decide)))
theorem line200 : Bound 15 26 8 4 86 :=
  (Bound.flip (@Bound.average 4 8 26 15 82 86 (Bound.flip line199) (by decide) (by decide)))
theorem core86 : Bound 26 15 4 8 86 := Bound.flip line200
#print axioms core86
