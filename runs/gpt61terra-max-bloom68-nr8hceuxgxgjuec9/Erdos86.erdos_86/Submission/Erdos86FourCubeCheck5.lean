import Submission.Erdos86FourCubeCommon
import Submission.Erdos86FourCubeCert

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Q4 cardinality certificate 5

The embedded DIMACS and LRAT strings are untrusted input.  `lrat_unsat`
reconstructs a propositional proof, and the following explicit valuation checks
that its clauses hold for the Boolean Q4 edge variables.  The counting gates
represent unary thresholds, whose arithmetic meaning is proved in Common.
This certificate excludes five centers.
-/
open Erdos86FourCube Erdos86FourCube.Q4Finite
namespace Erdos86FourCube.Q4Proof

lrat_unsat rawcert5 "p cnf 146 683
65 0
-66 0
-1 -5 -8 -2 0
-1 -6 -13 -3 0
-1 -7 -21 -4 0
-2 -9 -14 -3 0
-2 -10 -22 -4 0
-3 -15 -23 -4 0
-5 -11 -16 -6 0
-5 -12 -24 -7 0
-6 -17 -25 -7 0
-8 -11 -18 -9 0
-8 -12 -26 -10 0
-9 -19 -27 -10 0
-11 -20 -28 -12 0
-13 -16 -18 -14 0
-13 -17 -29 -15 0
-14 -19 -30 -15 0
-16 -20 -31 -17 0
-18 -20 -32 -19 0
-21 -24 -26 -22 0
-21 -25 -29 -23 0
-22 -27 -30 -23 0
-24 -28 -31 -25 0
-26 -28 -32 -27 0
-29 -31 -32 -30 0
-33 1 0
-33 2 0
-33 3 0
-33 4 0
33 -1 -2 -3 -4 0
1 2 3 4 -49 0
-1 2 3 4 49 0
1 -2 3 4 49 0
-1 -2 3 4 49 0
1 2 -3 4 49 0
-1 2 -3 4 49 0
1 -2 -3 4 49 0
-1 -2 -3 4 -49 0
1 2 3 -4 49 0
-1 2 3 -4 49 0
1 -2 3 -4 49 0
-1 -2 3 -4 -49 0
1 2 -3 -4 49 0
-1 2 -3 -4 -49 0
1 -2 -3 -4 -49 0
-1 -2 -3 -4 -49 0
-34 1 0
-34 5 0
-34 6 0
-34 7 0
34 -1 -5 -6 -7 0
1 5 6 7 -50 0
-1 5 6 7 50 0
1 -5 6 7 50 0
-1 -5 6 7 50 0
1 5 -6 7 50 0
-1 5 -6 7 50 0
1 -5 -6 7 50 0
-1 -5 -6 7 -50 0
1 5 6 -7 50 0
-1 5 6 -7 50 0
1 -5 6 -7 50 0
-1 -5 6 -7 -50 0
1 5 -6 -7 50 0
-1 5 -6 -7 -50 0
1 -5 -6 -7 -50 0
-1 -5 -6 -7 -50 0
-35 2 0
-35 8 0
-35 9 0
-35 10 0
35 -2 -8 -9 -10 0
2 8 9 10 -51 0
-2 8 9 10 51 0
2 -8 9 10 51 0
-2 -8 9 10 51 0
2 8 -9 10 51 0
-2 8 -9 10 51 0
2 -8 -9 10 51 0
-2 -8 -9 10 -51 0
2 8 9 -10 51 0
-2 8 9 -10 51 0
2 -8 9 -10 51 0
-2 -8 9 -10 -51 0
2 8 -9 -10 51 0
-2 8 -9 -10 -51 0
2 -8 -9 -10 -51 0
-2 -8 -9 -10 -51 0
-36 5 0
-36 8 0
-36 11 0
-36 12 0
36 -5 -8 -11 -12 0
5 8 11 12 -52 0
-5 8 11 12 52 0
5 -8 11 12 52 0
-5 -8 11 12 52 0
5 8 -11 12 52 0
-5 8 -11 12 52 0
5 -8 -11 12 52 0
-5 -8 -11 12 -52 0
5 8 11 -12 52 0
-5 8 11 -12 52 0
5 -8 11 -12 52 0
-5 -8 11 -12 -52 0
5 8 -11 -12 52 0
-5 8 -11 -12 -52 0
5 -8 -11 -12 -52 0
-5 -8 -11 -12 -52 0
-37 3 0
-37 13 0
-37 14 0
-37 15 0
37 -3 -13 -14 -15 0
3 13 14 15 -53 0
-3 13 14 15 53 0
3 -13 14 15 53 0
-3 -13 14 15 53 0
3 13 -14 15 53 0
-3 13 -14 15 53 0
3 -13 -14 15 53 0
-3 -13 -14 15 -53 0
3 13 14 -15 53 0
-3 13 14 -15 53 0
3 -13 14 -15 53 0
-3 -13 14 -15 -53 0
3 13 -14 -15 53 0
-3 13 -14 -15 -53 0
3 -13 -14 -15 -53 0
-3 -13 -14 -15 -53 0
-38 6 0
-38 13 0
-38 16 0
-38 17 0
38 -6 -13 -16 -17 0
6 13 16 17 -54 0
-6 13 16 17 54 0
6 -13 16 17 54 0
-6 -13 16 17 54 0
6 13 -16 17 54 0
-6 13 -16 17 54 0
6 -13 -16 17 54 0
-6 -13 -16 17 -54 0
6 13 16 -17 54 0
-6 13 16 -17 54 0
6 -13 16 -17 54 0
-6 -13 16 -17 -54 0
6 13 -16 -17 54 0
-6 13 -16 -17 -54 0
6 -13 -16 -17 -54 0
-6 -13 -16 -17 -54 0
-39 9 0
-39 14 0
-39 18 0
-39 19 0
39 -9 -14 -18 -19 0
9 14 18 19 -55 0
-9 14 18 19 55 0
9 -14 18 19 55 0
-9 -14 18 19 55 0
9 14 -18 19 55 0
-9 14 -18 19 55 0
9 -14 -18 19 55 0
-9 -14 -18 19 -55 0
9 14 18 -19 55 0
-9 14 18 -19 55 0
9 -14 18 -19 55 0
-9 -14 18 -19 -55 0
9 14 -18 -19 55 0
-9 14 -18 -19 -55 0
9 -14 -18 -19 -55 0
-9 -14 -18 -19 -55 0
-40 11 0
-40 16 0
-40 18 0
-40 20 0
40 -11 -16 -18 -20 0
11 16 18 20 -56 0
-11 16 18 20 56 0
11 -16 18 20 56 0
-11 -16 18 20 56 0
11 16 -18 20 56 0
-11 16 -18 20 56 0
11 -16 -18 20 56 0
-11 -16 -18 20 -56 0
11 16 18 -20 56 0
-11 16 18 -20 56 0
11 -16 18 -20 56 0
-11 -16 18 -20 -56 0
11 16 -18 -20 56 0
-11 16 -18 -20 -56 0
11 -16 -18 -20 -56 0
-11 -16 -18 -20 -56 0
-41 4 0
-41 21 0
-41 22 0
-41 23 0
41 -4 -21 -22 -23 0
4 21 22 23 -57 0
-4 21 22 23 57 0
4 -21 22 23 57 0
-4 -21 22 23 57 0
4 21 -22 23 57 0
-4 21 -22 23 57 0
4 -21 -22 23 57 0
-4 -21 -22 23 -57 0
4 21 22 -23 57 0
-4 21 22 -23 57 0
4 -21 22 -23 57 0
-4 -21 22 -23 -57 0
4 21 -22 -23 57 0
-4 21 -22 -23 -57 0
4 -21 -22 -23 -57 0
-4 -21 -22 -23 -57 0
-42 7 0
-42 21 0
-42 24 0
-42 25 0
42 -7 -21 -24 -25 0
7 21 24 25 -58 0
-7 21 24 25 58 0
7 -21 24 25 58 0
-7 -21 24 25 58 0
7 21 -24 25 58 0
-7 21 -24 25 58 0
7 -21 -24 25 58 0
-7 -21 -24 25 -58 0
7 21 24 -25 58 0
-7 21 24 -25 58 0
7 -21 24 -25 58 0
-7 -21 24 -25 -58 0
7 21 -24 -25 58 0
-7 21 -24 -25 -58 0
7 -21 -24 -25 -58 0
-7 -21 -24 -25 -58 0
-43 10 0
-43 22 0
-43 26 0
-43 27 0
43 -10 -22 -26 -27 0
10 22 26 27 -59 0
-10 22 26 27 59 0
10 -22 26 27 59 0
-10 -22 26 27 59 0
10 22 -26 27 59 0
-10 22 -26 27 59 0
10 -22 -26 27 59 0
-10 -22 -26 27 -59 0
10 22 26 -27 59 0
-10 22 26 -27 59 0
10 -22 26 -27 59 0
-10 -22 26 -27 -59 0
10 22 -26 -27 59 0
-10 22 -26 -27 -59 0
10 -22 -26 -27 -59 0
-10 -22 -26 -27 -59 0
-44 12 0
-44 24 0
-44 26 0
-44 28 0
44 -12 -24 -26 -28 0
12 24 26 28 -60 0
-12 24 26 28 60 0
12 -24 26 28 60 0
-12 -24 26 28 60 0
12 24 -26 28 60 0
-12 24 -26 28 60 0
12 -24 -26 28 60 0
-12 -24 -26 28 -60 0
12 24 26 -28 60 0
-12 24 26 -28 60 0
12 -24 26 -28 60 0
-12 -24 26 -28 -60 0
12 24 -26 -28 60 0
-12 24 -26 -28 -60 0
12 -24 -26 -28 -60 0
-12 -24 -26 -28 -60 0
-45 15 0
-45 23 0
-45 29 0
-45 30 0
45 -15 -23 -29 -30 0
15 23 29 30 -61 0
-15 23 29 30 61 0
15 -23 29 30 61 0
-15 -23 29 30 61 0
15 23 -29 30 61 0
-15 23 -29 30 61 0
15 -23 -29 30 61 0
-15 -23 -29 30 -61 0
15 23 29 -30 61 0
-15 23 29 -30 61 0
15 -23 29 -30 61 0
-15 -23 29 -30 -61 0
15 23 -29 -30 61 0
-15 23 -29 -30 -61 0
15 -23 -29 -30 -61 0
-15 -23 -29 -30 -61 0
-46 17 0
-46 25 0
-46 29 0
-46 31 0
46 -17 -25 -29 -31 0
17 25 29 31 -62 0
-17 25 29 31 62 0
17 -25 29 31 62 0
-17 -25 29 31 62 0
17 25 -29 31 62 0
-17 25 -29 31 62 0
17 -25 -29 31 62 0
-17 -25 -29 31 -62 0
17 25 29 -31 62 0
-17 25 29 -31 62 0
17 -25 29 -31 62 0
-17 -25 29 -31 -62 0
17 25 -29 -31 62 0
-17 25 -29 -31 -62 0
17 -25 -29 -31 -62 0
-17 -25 -29 -31 -62 0
-47 19 0
-47 27 0
-47 30 0
-47 32 0
47 -19 -27 -30 -32 0
19 27 30 32 -63 0
-19 27 30 32 63 0
19 -27 30 32 63 0
-19 -27 30 32 63 0
19 27 -30 32 63 0
-19 27 -30 32 63 0
19 -27 -30 32 63 0
-19 -27 -30 32 -63 0
19 27 30 -32 63 0
-19 27 30 -32 63 0
19 -27 30 -32 63 0
-19 -27 30 -32 -63 0
19 27 -30 -32 63 0
-19 27 -30 -32 -63 0
19 -27 -30 -32 -63 0
-19 -27 -30 -32 -63 0
-48 20 0
-48 28 0
-48 31 0
-48 32 0
48 -20 -28 -31 -32 0
20 28 31 32 -64 0
-20 28 31 32 64 0
20 -28 31 32 64 0
-20 -28 31 32 64 0
20 28 -31 32 64 0
-20 28 -31 32 64 0
20 -28 -31 32 64 0
-20 -28 -31 32 -64 0
20 28 31 -32 64 0
-20 28 31 -32 64 0
20 -28 31 -32 64 0
-20 -28 31 -32 -64 0
20 28 -31 -32 64 0
-20 28 -31 -32 -64 0
20 -28 -31 -32 -64 0
-20 -28 -31 -32 -64 0
-67 66 33 0
-67 66 65 0
-66 67 0
-33 -65 67 0
-68 66 33 0
-68 66 66 0
-66 68 0
-33 -66 68 0
-69 66 33 0
-69 66 66 0
-66 69 0
-33 -66 69 0
-70 66 33 0
-70 66 66 0
-66 70 0
-33 -66 70 0
-71 66 33 0
-71 66 66 0
-66 71 0
-33 -66 71 0
-72 67 34 0
-72 67 65 0
-67 72 0
-34 -65 72 0
-73 68 34 0
-73 68 67 0
-68 73 0
-34 -67 73 0
-74 69 34 0
-74 69 68 0
-69 74 0
-34 -68 74 0
-75 70 34 0
-75 70 69 0
-70 75 0
-34 -69 75 0
-76 71 34 0
-76 71 70 0
-71 76 0
-34 -70 76 0
-77 72 35 0
-77 72 65 0
-72 77 0
-35 -65 77 0
-78 73 35 0
-78 73 72 0
-73 78 0
-35 -72 78 0
-79 74 35 0
-79 74 73 0
-74 79 0
-35 -73 79 0
-80 75 35 0
-80 75 74 0
-75 80 0
-35 -74 80 0
-81 76 35 0
-81 76 75 0
-76 81 0
-35 -75 81 0
-82 77 36 0
-82 77 65 0
-77 82 0
-36 -65 82 0
-83 78 36 0
-83 78 77 0
-78 83 0
-36 -77 83 0
-84 79 36 0
-84 79 78 0
-79 84 0
-36 -78 84 0
-85 80 36 0
-85 80 79 0
-80 85 0
-36 -79 85 0
-86 81 36 0
-86 81 80 0
-81 86 0
-36 -80 86 0
-87 82 37 0
-87 82 65 0
-82 87 0
-37 -65 87 0
-88 83 37 0
-88 83 82 0
-83 88 0
-37 -82 88 0
-89 84 37 0
-89 84 83 0
-84 89 0
-37 -83 89 0
-90 85 37 0
-90 85 84 0
-85 90 0
-37 -84 90 0
-91 86 37 0
-91 86 85 0
-86 91 0
-37 -85 91 0
-92 87 38 0
-92 87 65 0
-87 92 0
-38 -65 92 0
-93 88 38 0
-93 88 87 0
-88 93 0
-38 -87 93 0
-94 89 38 0
-94 89 88 0
-89 94 0
-38 -88 94 0
-95 90 38 0
-95 90 89 0
-90 95 0
-38 -89 95 0
-96 91 38 0
-96 91 90 0
-91 96 0
-38 -90 96 0
-97 92 39 0
-97 92 65 0
-92 97 0
-39 -65 97 0
-98 93 39 0
-98 93 92 0
-93 98 0
-39 -92 98 0
-99 94 39 0
-99 94 93 0
-94 99 0
-39 -93 99 0
-100 95 39 0
-100 95 94 0
-95 100 0
-39 -94 100 0
-101 96 39 0
-101 96 95 0
-96 101 0
-39 -95 101 0
-102 97 40 0
-102 97 65 0
-97 102 0
-40 -65 102 0
-103 98 40 0
-103 98 97 0
-98 103 0
-40 -97 103 0
-104 99 40 0
-104 99 98 0
-99 104 0
-40 -98 104 0
-105 100 40 0
-105 100 99 0
-100 105 0
-40 -99 105 0
-106 101 40 0
-106 101 100 0
-101 106 0
-40 -100 106 0
-107 102 41 0
-107 102 65 0
-102 107 0
-41 -65 107 0
-108 103 41 0
-108 103 102 0
-103 108 0
-41 -102 108 0
-109 104 41 0
-109 104 103 0
-104 109 0
-41 -103 109 0
-110 105 41 0
-110 105 104 0
-105 110 0
-41 -104 110 0
-111 106 41 0
-111 106 105 0
-106 111 0
-41 -105 111 0
-112 107 42 0
-112 107 65 0
-107 112 0
-42 -65 112 0
-113 108 42 0
-113 108 107 0
-108 113 0
-42 -107 113 0
-114 109 42 0
-114 109 108 0
-109 114 0
-42 -108 114 0
-115 110 42 0
-115 110 109 0
-110 115 0
-42 -109 115 0
-116 111 42 0
-116 111 110 0
-111 116 0
-42 -110 116 0
-117 112 43 0
-117 112 65 0
-112 117 0
-43 -65 117 0
-118 113 43 0
-118 113 112 0
-113 118 0
-43 -112 118 0
-119 114 43 0
-119 114 113 0
-114 119 0
-43 -113 119 0
-120 115 43 0
-120 115 114 0
-115 120 0
-43 -114 120 0
-121 116 43 0
-121 116 115 0
-116 121 0
-43 -115 121 0
-122 117 44 0
-122 117 65 0
-117 122 0
-44 -65 122 0
-123 118 44 0
-123 118 117 0
-118 123 0
-44 -117 123 0
-124 119 44 0
-124 119 118 0
-119 124 0
-44 -118 124 0
-125 120 44 0
-125 120 119 0
-120 125 0
-44 -119 125 0
-126 121 44 0
-126 121 120 0
-121 126 0
-44 -120 126 0
-127 122 45 0
-127 122 65 0
-122 127 0
-45 -65 127 0
-128 123 45 0
-128 123 122 0
-123 128 0
-45 -122 128 0
-129 124 45 0
-129 124 123 0
-124 129 0
-45 -123 129 0
-130 125 45 0
-130 125 124 0
-125 130 0
-45 -124 130 0
-131 126 45 0
-131 126 125 0
-126 131 0
-45 -125 131 0
-132 127 46 0
-132 127 65 0
-127 132 0
-46 -65 132 0
-133 128 46 0
-133 128 127 0
-128 133 0
-46 -127 133 0
-134 129 46 0
-134 129 128 0
-129 134 0
-46 -128 134 0
-135 130 46 0
-135 130 129 0
-130 135 0
-46 -129 135 0
-136 131 46 0
-136 131 130 0
-131 136 0
-46 -130 136 0
-137 132 47 0
-137 132 65 0
-132 137 0
-47 -65 137 0
-138 133 47 0
-138 133 132 0
-133 138 0
-47 -132 138 0
-139 134 47 0
-139 134 133 0
-134 139 0
-47 -133 139 0
-140 135 47 0
-140 135 134 0
-135 140 0
-47 -134 140 0
-141 136 47 0
-141 136 135 0
-136 141 0
-47 -135 141 0
-142 137 48 0
-142 137 65 0
-137 142 0
-48 -65 142 0
-143 138 48 0
-143 138 137 0
-138 143 0
-48 -137 143 0
-144 139 48 0
-144 139 138 0
-139 144 0
-48 -138 144 0
-145 140 48 0
-145 140 139 0
-140 145 0
-48 -139 145 0
-146 141 48 0
-146 141 140 0
-141 146 0
-48 -140 146 0
146 0
" "684 -67 33 0 2 363 0
1 d 363 0
685 -68 0 2 368 0
1 d 368 0
686 -69 0 2 372 0
1 d 372 0
687 -70 0 2 376 0
1 d 376 0
688 -71 0 2 380 0
1 d 2 380 0
689 -73 34 0 685 387 0
1 d 387 0
690 -73 67 0 685 388 0
1 d 388 0
691 -74 0 686 685 392 0
1 d 685 392 0
692 -75 0 687 686 396 0
1 d 686 396 0
693 -76 0 688 687 400 0
1 d 688 687 400 0
694 -79 35 0 691 411 0
1 d 411 0
695 -79 73 0 691 412 0
1 d 412 0
696 -80 0 692 691 416 0
1 d 691 416 0
697 -81 0 693 692 420 0
1 d 693 692 420 0
698 -85 36 0 696 435 0
1 d 435 0
699 -85 79 0 696 436 0
1 d 436 0
700 -86 0 697 696 440 0
1 d 697 696 440 0
701 -91 37 0 700 459 0
1 d 459 0
702 -91 85 0 700 460 0
1 d 700 460 0
703 -91 0 701 702 111 113 699 694 69 71 6 0
1 d 701 702 0
704 -36 -38 0 134 132 90 92 9 0
705 -96 0 703 480 479 132 133 704 698 456 455 431 111 695 4 689 48 0
1 d 703 480 479 0
706 -38 -39 0 155 154 133 134 16 0
707 85 -101 0 705 500 499 706 475 154 153 456 455 111 6 28 69 684 694 690 432 407 0
1 d 500 0
708 -101 0 705 499 153 155 707 698 91 92 12 0
1 d 705 499 707 0
709 -85 -40 0 176 174 698 699 91 694 12 71 0
710 13 -106 0 708 519 709 176 174 520 112 133 455 475 495 496 153 471 12 451 70 91 694 431 0
711 -106 0 708 520 519 174 175 176 709 710 16 113 154 455 495 476 475 451 132 704 9 431 49 695 689 0
1 d 708 520 519 709 710 0
712 -35 -41 0 197 195 69 72 7 0
713 14 -11 90 36 -111 0 711 539 712 694 431 540 113 154 451 476 495 515 516 175 491 471 472 132 447 9 427 49 407 689 0
714 3 90 36 -111 0 711 539 712 694 431 540 29 111 684 451 690 476 407 427 447 472 496 516 491 492 706 467 0
715 36 -9 -2 85 -111 0 711 539 712 694 540 431 456 714 6 113 154 713 451 174 476 515 495 0
716 -9 -2 85 -111 0 711 539 712 694 540 715 90 91 92 704 3 12 48 155 176 689 515 407 495 432 475 456 0
1 d 715 0
717 -36 -2 85 -111 0 711 716 153 539 712 694 540 90 91 704 3 27 48 684 689 383 407 403 432 428 456 452 475 471 495 491 516 0
718 -2 85 -111 0 711 539 712 694 198 195 540 716 153 717 431 456 714 8 114 451 476 495 515 516 174 175 176 491 713 16 471 133 0
1 d 716 717 713 0
719 36 85 -111 0 711 539 712 694 718 28 684 690 407 432 456 198 195 540 427 714 452 8 476 114 447 472 496 516 491 492 706 467 0
1 d 714 0
720 -39 -36 0 92 91 153 155 12 0
721 85 -111 0 711 539 712 694 540 718 28 684 690 407 432 456 719 90 92 704 475 720 495 515 516 175 491 9 471 50 452 383 428 403 0
1 d 540 718 719 0
722 -111 0 711 539 712 694 721 699 0
1 d 711 539 721 0
723 -36 -42 0 218 216 90 93 10 0
724 -90 36 0 698 456 455 431 111 113 694 69 71 6 0
1 d 698 0
725 -79 0 694 695 69 70 689 48 49 3 0
1 d 694 695 0
726 -40 -35 0 71 70 174 176 12 0
1 d 12 0
727 89 -100 90 0 476 495 496 706 471 0
1 d 476 496 0
728 -35 -2 -116 0 725 722 559 723 431 724 560 71 712 535 726 515 727 451 111 113 6 0
729 -89 35 36 0 725 431 451 452 111 112 427 407 689 48 50 4 0
730 -34 -37 0 112 111 48 50 4 0
1 d 4 0
731 -41 -37 0 114 111 195 198 8 0
732 -37 100 -110 0 112 113 731 535 515 175 176 16 0
733 -38 -42 0 219 216 132 135 11 0
734 -105 -6 37 35 -42 0 723 729 733 471 724 727 515 516 174 175 492 9 467 49 447 689 427 407 0
735 105 35 -116 0 722 559 723 729 733 471 560 724 727 732 217 216 535 536 195 5 27 48 684 689 383 407 403 427 423 447 443 467 463 492 488 512 0
1 d 463 488 0
736 35 -116 0 722 559 733 723 724 560 729 727 732 471 735 516 734 492 50 467 689 447 407 427 0
1 d 559 560 735 734 0
737 -116 0 736 69 728 0
1 d 736 728 0
738 -85 0 725 699 0
1 d 699 0
739 -42 -43 0 239 238 217 218 21 0
740 -39 -43 0 240 237 153 156 14 0
1 d 153 0
741 36 67 -93 -16 -11 35 37 0 690 407 427 447 467 468 132 443 9 423 49 403 383 0
1 d 468 443 0
742 -36 -43 0 239 237 91 93 13 0
743 67 -93 35 37 -121 0 725 737 579 742 724 431 451 727 740 580 739 555 690 407 427 447 472 467 491 134 516 741 536 174 511 0
744 -33 -43 0 238 237 28 30 7 0
1 d 237 28 7 0
745 93 89 -121 0 737 579 742 724 727 740 580 739 555 469 487 472 491 516 512 536 0
746 37 -121 0 725 737 579 744 684 742 431 724 580 739 555 451 727 745 743 712 726 535 515 0
1 d 745 743 0
747 -121 0 737 725 580 579 739 555 742 724 431 744 684 690 746 730 732 383 727 408 452 427 0
1 d 737 580 579 746 0
748 -35 -37 0 113 111 69 71 6 0
1 d 6 0
749 88 40 -93 39 110 89 41 -120 0 472 467 491 733 511 555 531 576 551 0
750 -36 110 -120 0 723 742 555 575 0
751 -93 39 88 110 89 41 -14 -13 -120 0 467 749 134 176 16 0
1 d 749 0
752 109 110 -120 0 556 575 576 739 551 0
1 d 556 576 0
753 39 88 110 89 41 -14 -13 -120 0 752 531 472 751 491 487 512 0
1 d 751 0
754 -37 67 -120 0 725 738 690 112 113 730 731 383 408 432 456 748 403 428 452 727 732 750 423 448 472 752 531 753 155 706 16 467 175 492 511 0
1 d 730 753 16 0
755 -40 -44 0 261 258 174 177 15 0
756 93 -99 89 0 469 492 472 0
1 d 469 492 0
757 -35 -44 0 260 258 70 72 13 0
1 d 70 13 0
758 -34 -44 0 259 258 49 51 10 0
1 d 258 49 10 0
759 88 -99 89 0 756 472 467 491 706 0
1 d 472 706 0
760 -37 100 42 -120 0 754 732 684 555 744 575 0
1 d 732 0
761 -41 -44 0 260 259 196 197 21 0
1 d 21 0
762 104 -126 0 725 738 747 599 761 757 758 689 407 432 456 755 600 513 531 493 752 473 535 727 515 0
763 89 -126 0 725 738 747 599 755 762 511 761 757 758 689 407 432 456 600 727 759 515 535 750 427 447 754 760 684 216 217 27 30 5 0
1 d 762 0
764 -126 0 747 725 738 600 599 757 758 689 407 432 456 763 451 729 704 720 723 475 760 495 0
1 d 747 600 599 763 0
765 -37 -120 -45 0 280 279 111 754 8 684 30 0
766 -110 -89 41 -45 0 725 738 557 535 577 765 451 431 432 90 92 704 720 455 475 495 515 175 726 9 407 50 689 0
1 d 557 577 0
767 -120 110 -89 -45 0 725 765 750 451 431 0
1 d 765 0
768 -89 41 -131 0 764 725 619 280 279 620 766 767 595 757 758 689 407 432 451 452 111 428 8 403 30 383 684 0
1 d 766 767 452 0
769 -36 109 -119 0 723 742 551 571 0
1 d 723 742 0
770 -37 34 35 40 -119 89 41 -45 0 282 281 280 279 111 112 113 454 8 17 18 30 135 156 684 471 383 491 403 511 531 769 423 448 467 487 507 527 552 571 572 739 547 0
1 d 111 454 769 423 448 507 527 552 572 739 547 0
771 -43 -45 0 282 280 238 240 23 0
1 d 238 0
772 -42 -45 0 281 280 217 219 22 0
773 120 41 -131 0 764 768 619 772 771 620 595 596 755 757 758 689 407 770 571 551 531 511 759 447 427 704 720 471 491 0
1 d 758 770 0
774 -36 -99 89 0 704 720 471 491 0
775 -33 -45 0 280 279 29 30 8 0
1 d 280 29 8 0
776 41 37 -131 0 764 738 455 619 775 684 772 771 768 773 727 575 555 535 516 515 756 774 174 175 726 741 0
1 d 768 726 0
777 -39 -45 0 282 279 154 156 18 0
1 d 154 0
778 93 -104 89 39 0 756 487 512 0
1 d 756 487 512 0
779 -40 -93 35 37 67 0 690 407 174 175 741 90 704 9 467 50 447 383 428 403 0
1 d 174 741 9 428 403 0
780 37 -131 0 764 722 725 619 777 775 684 690 772 771 620 776 542 712 761 407 595 432 575 451 555 536 778 779 511 759 774 447 427 0
1 d 722 620 776 542 0
781 -131 0 764 619 775 684 780 731 754 773 0
1 d 764 619 780 731 754 773 0
782 -99 89 39 -136 0 781 738 453 456 727 639 303 302 301 300 640 759 774 491 471 132 133 134 733 11 17 19 51 114 279 177 689 447 615 515 427 407 408 712 757 383 535 595 684 555 744 575 0
1 d 132 133 733 757 0
783 -44 -46 0 303 301 259 261 24 0
1 d 259 0
784 -42 -33 0 30 27 216 217 5 0
1 d 30 217 0
785 -41 -46 0 302 301 196 198 22 0
1 d 22 0
786 -40 -46 0 303 300 175 177 19 0
1 d 175 0
787 99 -136 0 781 738 639 786 785 783 640 493 511 473 531 453 456 727 515 535 752 595 615 616 771 772 591 551 571 0
788 -45 -136 0 781 725 787 639 302 300 279 775 777 17 684 782 112 690 451 431 432 90 91 407 408 69 383 3 48 0
1 d 279 777 90 91 69 3 48 0
789 -37 -46 0 302 300 112 114 17 0
1 d 112 17 0
790 -36 95 -136 0 781 639 783 640 788 615 595 786 785 720 750 495 535 515 0
791 36 -136 0 781 738 725 639 789 455 783 640 788 615 595 787 786 785 301 300 431 451 782 759 727 740 447 515 575 427 535 555 216 784 11 684 50 690 383 408 0
1 d 640 788 787 301 300 782 740 216 11 50 383 408 0
792 -136 0 781 738 639 789 455 791 704 790 475 0
1 d 781 639 789 791 790 0
793 -41 -47 0 323 322 197 198 23 0
1 d 197 198 23 0
794 -46 -47 0 324 323 302 303 26 0
1 d 302 303 0
795 -44 -47 0 324 322 260 261 25 0
1 d 260 261 0
796 119 -141 0 792 738 659 795 660 794 635 793 573 591 553 616 533 595 513 752 493 535 473 516 453 727 456 0
1 d 573 553 616 533 513 493 473 453 456 0
797 -37 -47 0 323 321 113 114 18 0
1 d 323 113 114 18 0
798 -40 -47 0 324 321 176 177 20 0
1 d 324 176 177 0
799 -100 37 0 738 725 455 727 451 431 704 720 475 495 0
1 d 738 455 704 720 475 495 0
800 -35 -47 0 322 321 71 72 14 0
1 d 322 321 71 72 14 0
801 -33 -141 0 792 659 793 798 797 799 515 535 795 660 794 635 744 775 784 615 555 595 575 0
1 d 744 775 784 0
802 -120 -141 0 725 792 659 797 800 801 684 690 407 432 451 793 798 799 515 535 752 750 531 427 511 447 759 0
1 d 799 515 752 750 0
803 -141 0 792 725 660 659 793 794 635 795 796 797 798 800 801 684 690 407 432 451 802 595 615 771 772 571 551 531 511 774 759 427 447 0
1 d 792 660 659 796 797 800 801 690 432 802 771 772 774 759 0
804 48 0 803 683 679 0
1 d 679 0
805 140 0 803 683 680 0
1 d 803 683 680 0
806 20 0 804 342 0
1 d 342 0
807 28 0 804 343 0
1 d 343 0
808 31 0 804 344 0
1 d 344 0
809 32 0 804 345 0
1 d 804 345 0
810 -45 0 809 808 281 282 26 0
1 d 281 282 26 0
811 129 130 0 805 636 655 656 794 631 0
1 d 636 656 794 631 0
812 -43 0 809 807 239 240 25 0
1 d 239 240 25 0
813 -42 0 808 807 218 219 24 0
1 d 218 219 24 0
814 119 120 0 805 810 596 615 811 611 591 783 795 635 655 0
1 d 596 811 611 591 783 795 0
815 -41 120 0 805 810 761 785 793 595 655 615 635 0
1 d 761 785 793 0
816 -40 120 0 805 810 755 786 798 595 655 615 635 0
1 d 805 810 755 786 798 595 655 615 635 0
817 -39 0 809 806 155 156 20 0
1 d 809 155 156 20 0
818 -36 0 807 806 92 93 15 0
1 d 807 92 93 15 0
819 -84 0 818 725 431 0
1 d 725 431 0
820 -38 0 806 808 134 135 19 0
1 d 806 808 134 135 19 0
821 -89 0 819 818 451 729 748 0
1 d 819 451 729 748 0
822 -94 0 821 820 471 0
1 d 471 0
823 -99 0 822 817 491 0
1 d 822 491 0
824 120 0 812 823 813 814 815 816 571 511 551 531 0
1 d 814 815 816 571 551 531 0
825 -90 0 818 724 0
1 d 724 0
826 -100 0 821 825 727 0
1 d 825 727 0
827 -105 0 823 826 516 0
1 d 516 0
828 -37 0 824 813 826 760 0
1 d 826 760 0
829 115 0 824 812 575 0
1 d 824 812 575 0
830 110 0 829 813 555 0
1 d 829 813 555 0
831 41 0 830 827 535 0
1 d 535 0
832 104 0 830 827 536 0
1 d 830 827 536 0
833 4 0 831 195 0
1 d 195 0
834 21 0 831 196 0
1 d 196 0
835 -35 0 831 712 0
1 d 831 712 0
836 93 0 832 821 817 778 0
1 d 821 817 778 0
837 40 0 832 823 511 0
1 d 832 823 511 0
838 88 0 836 820 467 0
1 d 820 467 0
839 67 0 836 837 828 835 779 0
1 d 836 837 779 0
840 83 0 838 828 447 0
1 d 838 828 447 0
841 33 0 839 684 0
1 d 839 684 0
842 78 0 840 818 427 0
1 d 840 818 427 0
843 1 0 841 27 0
1 d 841 27 0
844 73 0 842 835 407 0
1 d 842 835 407 0
845 -7 0 843 833 834 5 0
1 d 843 833 834 5 0
846 34 0 844 689 0
1 d 844 689 0
847 0 846 845 51 0
"

def val5 (g : Fin 32 → Bool) : Sat.Valuation
  | 0 => g 0 = true
  | 1 => g 1 = true
  | 2 => g 2 = true
  | 3 => g 3 = true
  | 4 => g 4 = true
  | 5 => g 5 = true
  | 6 => g 6 = true
  | 7 => g 7 = true
  | 8 => g 8 = true
  | 9 => g 9 = true
  | 10 => g 10 = true
  | 11 => g 11 = true
  | 12 => g 12 = true
  | 13 => g 13 = true
  | 14 => g 14 = true
  | 15 => g 15 = true
  | 16 => g 16 = true
  | 17 => g 17 = true
  | 18 => g 18 = true
  | 19 => g 19 = true
  | 20 => g 20 = true
  | 21 => g 21 = true
  | 22 => g 22 = true
  | 23 => g 23 = true
  | 24 => g 24 = true
  | 25 => g 25 = true
  | 26 => g 26 = true
  | 27 => g 27 = true
  | 28 => g 28 = true
  | 29 => g 29 = true
  | 30 => g 30 = true
  | 31 => g 31 = true
  | 32 => centerB g 0 = true
  | 33 => centerB g 1 = true
  | 34 => centerB g 2 = true
  | 35 => centerB g 3 = true
  | 36 => centerB g 4 = true
  | 37 => centerB g 5 = true
  | 38 => centerB g 6 = true
  | 39 => centerB g 7 = true
  | 40 => centerB g 8 = true
  | 41 => centerB g 9 = true
  | 42 => centerB g 10 = true
  | 43 => centerB g 11 = true
  | 44 => centerB g 12 = true
  | 45 => centerB g 13 = true
  | 46 => centerB g 14 = true
  | 47 => centerB g 15 = true
  | 48 => lowB g 0 = true
  | 49 => lowB g 1 = true
  | 50 => lowB g 2 = true
  | 51 => lowB g 3 = true
  | 52 => lowB g 4 = true
  | 53 => lowB g 5 = true
  | 54 => lowB g 6 = true
  | 55 => lowB g 7 = true
  | 56 => lowB g 8 = true
  | 57 => lowB g 9 = true
  | 58 => lowB g 10 = true
  | 59 => lowB g 11 = true
  | 60 => lowB g 12 = true
  | 61 => lowB g 13 = true
  | 62 => lowB g 14 = true
  | 63 => lowB g 15 = true
  | 64 => true = true
  | 65 => false = true
  | 66 => threshold 1 [centerB g 0] = true
  | 67 => threshold 2 [centerB g 0] = true
  | 68 => threshold 3 [centerB g 0] = true
  | 69 => threshold 4 [centerB g 0] = true
  | 70 => threshold 5 [centerB g 0] = true
  | 71 => threshold 1 [centerB g 1, centerB g 0] = true
  | 72 => threshold 2 [centerB g 1, centerB g 0] = true
  | 73 => threshold 3 [centerB g 1, centerB g 0] = true
  | 74 => threshold 4 [centerB g 1, centerB g 0] = true
  | 75 => threshold 5 [centerB g 1, centerB g 0] = true
  | 76 => threshold 1 [centerB g 2, centerB g 1, centerB g 0] = true
  | 77 => threshold 2 [centerB g 2, centerB g 1, centerB g 0] = true
  | 78 => threshold 3 [centerB g 2, centerB g 1, centerB g 0] = true
  | 79 => threshold 4 [centerB g 2, centerB g 1, centerB g 0] = true
  | 80 => threshold 5 [centerB g 2, centerB g 1, centerB g 0] = true
  | 81 => threshold 1 [centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 82 => threshold 2 [centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 83 => threshold 3 [centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 84 => threshold 4 [centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 85 => threshold 5 [centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 86 => threshold 1 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 87 => threshold 2 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 88 => threshold 3 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 89 => threshold 4 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 90 => threshold 5 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 91 => threshold 1 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 92 => threshold 2 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 93 => threshold 3 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 94 => threshold 4 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 95 => threshold 5 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 96 => threshold 1 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 97 => threshold 2 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 98 => threshold 3 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 99 => threshold 4 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 100 => threshold 5 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 101 => threshold 1 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 102 => threshold 2 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 103 => threshold 3 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 104 => threshold 4 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 105 => threshold 5 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 106 => threshold 1 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 107 => threshold 2 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 108 => threshold 3 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 109 => threshold 4 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 110 => threshold 5 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 111 => threshold 1 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 112 => threshold 2 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 113 => threshold 3 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 114 => threshold 4 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 115 => threshold 5 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 116 => threshold 1 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 117 => threshold 2 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 118 => threshold 3 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 119 => threshold 4 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 120 => threshold 5 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 121 => threshold 1 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 122 => threshold 2 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 123 => threshold 3 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 124 => threshold 4 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 125 => threshold 5 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 126 => threshold 1 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 127 => threshold 2 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 128 => threshold 3 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 129 => threshold 4 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 130 => threshold 5 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 131 => threshold 1 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 132 => threshold 2 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 133 => threshold 3 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 134 => threshold 4 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 135 => threshold 5 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 136 => threshold 1 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 137 => threshold 2 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 138 => threshold 3 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 139 => threshold 4 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 140 => threshold 5 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 141 => threshold 1 [centerB g 15, centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 142 => threshold 2 [centerB g 15, centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 143 => threshold 3 [centerB g 15, centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 144 => threshold 4 [centerB g 15, centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | 145 => threshold 5 [centerB g 15, centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0] = true
  | _ => False

theorem imposs5 (g : Fin 32 → Bool) (hf : Q4Atoms.squarefree g = true)
    (hc : 5 ≤ numTrue (centerList g))
    : False := by
  have hC : threshold 5 (centerList g) = true := (threshold_correct _ _).2 hc
  apply rawcert5 (val5 g)
  refine satAnd (val5 g) ?_ ?_
  · refine satAnd (val5 g) ?_ ?_
    · refine satAnd (val5 g) ?_ ?_
      · refine satAnd (val5 g) ?_ ?_
        · refine satAnd (val5 g) ?_ ?_
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact fun h => h rfl
                  · apply satOne (val5 g)
                    exact fun h => nomatch h
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact fun a b c d => sq0 g hf ⟨a, b, c, d⟩
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact fun a b c d => sq1 g hf ⟨a, b, c, d⟩
                    · apply satOne (val5 g)
                      exact fun a b c d => sq2 g hf ⟨a, b, c, d⟩
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact fun a b c d => sq3 g hf ⟨a, b, c, d⟩
                  · apply satOne (val5 g)
                    exact fun a b c d => sq4 g hf ⟨a, b, c, d⟩
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact fun a b c d => sq5 g hf ⟨a, b, c, d⟩
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact fun a b c d => sq6 g hf ⟨a, b, c, d⟩
                    · apply satOne (val5 g)
                      exact fun a b c d => sq7 g hf ⟨a, b, c, d⟩
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact fun a b c d => sq8 g hf ⟨a, b, c, d⟩
                  · apply satOne (val5 g)
                    exact fun a b c d => sq9 g hf ⟨a, b, c, d⟩
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact fun a b c d => sq10 g hf ⟨a, b, c, d⟩
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact fun a b c d => sq11 g hf ⟨a, b, c, d⟩
                    · apply satOne (val5 g)
                      exact fun a b c d => sq12 g hf ⟨a, b, c, d⟩
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact fun a b c d => sq13 g hf ⟨a, b, c, d⟩
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact fun a b c d => sq14 g hf ⟨a, b, c, d⟩
                    · apply satOne (val5 g)
                      exact fun a b c d => sq15 g hf ⟨a, b, c, d⟩
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact fun a b c d => sq16 g hf ⟨a, b, c, d⟩
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact fun a b c d => sq17 g hf ⟨a, b, c, d⟩
                    · apply satOne (val5 g)
                      exact fun a b c d => sq18 g hf ⟨a, b, c, d⟩
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact fun a b c d => sq19 g hf ⟨a, b, c, d⟩
                  · apply satOne (val5 g)
                    exact fun a b c d => sq20 g hf ⟨a, b, c, d⟩
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact fun a b c d => sq21 g hf ⟨a, b, c, d⟩
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact fun a b c d => sq22 g hf ⟨a, b, c, d⟩
                    · apply satOne (val5 g)
                      exact fun a b c d => sq23 g hf ⟨a, b, c, d⟩
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full0 (g 0) (g 1) (g 2) (g 3)
                  · apply satOne (val5 g)
                    exact full1 (g 0) (g 1) (g 2) (g 3)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full2 (g 0) (g 1) (g 2) (g 3)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full3 (g 0) (g 1) (g 2) (g 3)
                    · apply satOne (val5 g)
                      exact full4 (g 0) (g 1) (g 2) (g 3)
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low0 (g 0) (g 1) (g 2) (g 3)
                  · apply satOne (val5 g)
                    exact low1 (g 0) (g 1) (g 2) (g 3)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low2 (g 0) (g 1) (g 2) (g 3)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low3 (g 0) (g 1) (g 2) (g 3)
                    · apply satOne (val5 g)
                      exact low4 (g 0) (g 1) (g 2) (g 3)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low5 (g 0) (g 1) (g 2) (g 3)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low6 (g 0) (g 1) (g 2) (g 3)
                    · apply satOne (val5 g)
                      exact low7 (g 0) (g 1) (g 2) (g 3)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low8 (g 0) (g 1) (g 2) (g 3)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low9 (g 0) (g 1) (g 2) (g 3)
                    · apply satOne (val5 g)
                      exact low10 (g 0) (g 1) (g 2) (g 3)
        · refine satAnd (val5 g) ?_ ?_
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low11 (g 0) (g 1) (g 2) (g 3)
                  · apply satOne (val5 g)
                    exact low12 (g 0) (g 1) (g 2) (g 3)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low13 (g 0) (g 1) (g 2) (g 3)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low14 (g 0) (g 1) (g 2) (g 3)
                    · apply satOne (val5 g)
                      exact low15 (g 0) (g 1) (g 2) (g 3)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full0 (g 0) (g 4) (g 5) (g 6)
                  · apply satOne (val5 g)
                    exact full1 (g 0) (g 4) (g 5) (g 6)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full2 (g 0) (g 4) (g 5) (g 6)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full3 (g 0) (g 4) (g 5) (g 6)
                    · apply satOne (val5 g)
                      exact full4 (g 0) (g 4) (g 5) (g 6)
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low0 (g 0) (g 4) (g 5) (g 6)
                  · apply satOne (val5 g)
                    exact low1 (g 0) (g 4) (g 5) (g 6)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low2 (g 0) (g 4) (g 5) (g 6)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low3 (g 0) (g 4) (g 5) (g 6)
                    · apply satOne (val5 g)
                      exact low4 (g 0) (g 4) (g 5) (g 6)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low5 (g 0) (g 4) (g 5) (g 6)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low6 (g 0) (g 4) (g 5) (g 6)
                    · apply satOne (val5 g)
                      exact low7 (g 0) (g 4) (g 5) (g 6)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low8 (g 0) (g 4) (g 5) (g 6)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low9 (g 0) (g 4) (g 5) (g 6)
                    · apply satOne (val5 g)
                      exact low10 (g 0) (g 4) (g 5) (g 6)
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low11 (g 0) (g 4) (g 5) (g 6)
                  · apply satOne (val5 g)
                    exact low12 (g 0) (g 4) (g 5) (g 6)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low13 (g 0) (g 4) (g 5) (g 6)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low14 (g 0) (g 4) (g 5) (g 6)
                    · apply satOne (val5 g)
                      exact low15 (g 0) (g 4) (g 5) (g 6)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full0 (g 1) (g 7) (g 8) (g 9)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full1 (g 1) (g 7) (g 8) (g 9)
                    · apply satOne (val5 g)
                      exact full2 (g 1) (g 7) (g 8) (g 9)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full3 (g 1) (g 7) (g 8) (g 9)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full4 (g 1) (g 7) (g 8) (g 9)
                    · apply satOne (val5 g)
                      exact low0 (g 1) (g 7) (g 8) (g 9)
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low1 (g 1) (g 7) (g 8) (g 9)
                  · apply satOne (val5 g)
                    exact low2 (g 1) (g 7) (g 8) (g 9)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low3 (g 1) (g 7) (g 8) (g 9)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low4 (g 1) (g 7) (g 8) (g 9)
                    · apply satOne (val5 g)
                      exact low5 (g 1) (g 7) (g 8) (g 9)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low6 (g 1) (g 7) (g 8) (g 9)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low7 (g 1) (g 7) (g 8) (g 9)
                    · apply satOne (val5 g)
                      exact low8 (g 1) (g 7) (g 8) (g 9)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low9 (g 1) (g 7) (g 8) (g 9)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low10 (g 1) (g 7) (g 8) (g 9)
                    · apply satOne (val5 g)
                      exact low11 (g 1) (g 7) (g 8) (g 9)
      · refine satAnd (val5 g) ?_ ?_
        · refine satAnd (val5 g) ?_ ?_
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low12 (g 1) (g 7) (g 8) (g 9)
                  · apply satOne (val5 g)
                    exact low13 (g 1) (g 7) (g 8) (g 9)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low14 (g 1) (g 7) (g 8) (g 9)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low15 (g 1) (g 7) (g 8) (g 9)
                    · apply satOne (val5 g)
                      exact full0 (g 4) (g 7) (g 10) (g 11)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full1 (g 4) (g 7) (g 10) (g 11)
                  · apply satOne (val5 g)
                    exact full2 (g 4) (g 7) (g 10) (g 11)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full3 (g 4) (g 7) (g 10) (g 11)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full4 (g 4) (g 7) (g 10) (g 11)
                    · apply satOne (val5 g)
                      exact low0 (g 4) (g 7) (g 10) (g 11)
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low1 (g 4) (g 7) (g 10) (g 11)
                  · apply satOne (val5 g)
                    exact low2 (g 4) (g 7) (g 10) (g 11)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low3 (g 4) (g 7) (g 10) (g 11)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low4 (g 4) (g 7) (g 10) (g 11)
                    · apply satOne (val5 g)
                      exact low5 (g 4) (g 7) (g 10) (g 11)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low6 (g 4) (g 7) (g 10) (g 11)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low7 (g 4) (g 7) (g 10) (g 11)
                    · apply satOne (val5 g)
                      exact low8 (g 4) (g 7) (g 10) (g 11)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low9 (g 4) (g 7) (g 10) (g 11)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low10 (g 4) (g 7) (g 10) (g 11)
                    · apply satOne (val5 g)
                      exact low11 (g 4) (g 7) (g 10) (g 11)
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low12 (g 4) (g 7) (g 10) (g 11)
                  · apply satOne (val5 g)
                    exact low13 (g 4) (g 7) (g 10) (g 11)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low14 (g 4) (g 7) (g 10) (g 11)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low15 (g 4) (g 7) (g 10) (g 11)
                    · apply satOne (val5 g)
                      exact full0 (g 2) (g 12) (g 13) (g 14)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full1 (g 2) (g 12) (g 13) (g 14)
                  · apply satOne (val5 g)
                    exact full2 (g 2) (g 12) (g 13) (g 14)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full3 (g 2) (g 12) (g 13) (g 14)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full4 (g 2) (g 12) (g 13) (g 14)
                    · apply satOne (val5 g)
                      exact low0 (g 2) (g 12) (g 13) (g 14)
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low1 (g 2) (g 12) (g 13) (g 14)
                  · apply satOne (val5 g)
                    exact low2 (g 2) (g 12) (g 13) (g 14)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low3 (g 2) (g 12) (g 13) (g 14)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low4 (g 2) (g 12) (g 13) (g 14)
                    · apply satOne (val5 g)
                      exact low5 (g 2) (g 12) (g 13) (g 14)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low6 (g 2) (g 12) (g 13) (g 14)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low7 (g 2) (g 12) (g 13) (g 14)
                    · apply satOne (val5 g)
                      exact low8 (g 2) (g 12) (g 13) (g 14)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low9 (g 2) (g 12) (g 13) (g 14)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low10 (g 2) (g 12) (g 13) (g 14)
                    · apply satOne (val5 g)
                      exact low11 (g 2) (g 12) (g 13) (g 14)
        · refine satAnd (val5 g) ?_ ?_
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low12 (g 2) (g 12) (g 13) (g 14)
                  · apply satOne (val5 g)
                    exact low13 (g 2) (g 12) (g 13) (g 14)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low14 (g 2) (g 12) (g 13) (g 14)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low15 (g 2) (g 12) (g 13) (g 14)
                    · apply satOne (val5 g)
                      exact full0 (g 5) (g 12) (g 15) (g 16)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full1 (g 5) (g 12) (g 15) (g 16)
                  · apply satOne (val5 g)
                    exact full2 (g 5) (g 12) (g 15) (g 16)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full3 (g 5) (g 12) (g 15) (g 16)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full4 (g 5) (g 12) (g 15) (g 16)
                    · apply satOne (val5 g)
                      exact low0 (g 5) (g 12) (g 15) (g 16)
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low1 (g 5) (g 12) (g 15) (g 16)
                  · apply satOne (val5 g)
                    exact low2 (g 5) (g 12) (g 15) (g 16)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low3 (g 5) (g 12) (g 15) (g 16)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low4 (g 5) (g 12) (g 15) (g 16)
                    · apply satOne (val5 g)
                      exact low5 (g 5) (g 12) (g 15) (g 16)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low6 (g 5) (g 12) (g 15) (g 16)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low7 (g 5) (g 12) (g 15) (g 16)
                    · apply satOne (val5 g)
                      exact low8 (g 5) (g 12) (g 15) (g 16)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low9 (g 5) (g 12) (g 15) (g 16)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low10 (g 5) (g 12) (g 15) (g 16)
                    · apply satOne (val5 g)
                      exact low11 (g 5) (g 12) (g 15) (g 16)
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low12 (g 5) (g 12) (g 15) (g 16)
                  · apply satOne (val5 g)
                    exact low13 (g 5) (g 12) (g 15) (g 16)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low14 (g 5) (g 12) (g 15) (g 16)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low15 (g 5) (g 12) (g 15) (g 16)
                    · apply satOne (val5 g)
                      exact full0 (g 8) (g 13) (g 17) (g 18)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full1 (g 8) (g 13) (g 17) (g 18)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full2 (g 8) (g 13) (g 17) (g 18)
                    · apply satOne (val5 g)
                      exact full3 (g 8) (g 13) (g 17) (g 18)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full4 (g 8) (g 13) (g 17) (g 18)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low0 (g 8) (g 13) (g 17) (g 18)
                    · apply satOne (val5 g)
                      exact low1 (g 8) (g 13) (g 17) (g 18)
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low2 (g 8) (g 13) (g 17) (g 18)
                  · apply satOne (val5 g)
                    exact low3 (g 8) (g 13) (g 17) (g 18)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low4 (g 8) (g 13) (g 17) (g 18)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low5 (g 8) (g 13) (g 17) (g 18)
                    · apply satOne (val5 g)
                      exact low6 (g 8) (g 13) (g 17) (g 18)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low7 (g 8) (g 13) (g 17) (g 18)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low8 (g 8) (g 13) (g 17) (g 18)
                    · apply satOne (val5 g)
                      exact low9 (g 8) (g 13) (g 17) (g 18)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low10 (g 8) (g 13) (g 17) (g 18)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low11 (g 8) (g 13) (g 17) (g 18)
                    · apply satOne (val5 g)
                      exact low12 (g 8) (g 13) (g 17) (g 18)
    · refine satAnd (val5 g) ?_ ?_
      · refine satAnd (val5 g) ?_ ?_
        · refine satAnd (val5 g) ?_ ?_
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low13 (g 8) (g 13) (g 17) (g 18)
                  · apply satOne (val5 g)
                    exact low14 (g 8) (g 13) (g 17) (g 18)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low15 (g 8) (g 13) (g 17) (g 18)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full0 (g 10) (g 15) (g 17) (g 19)
                    · apply satOne (val5 g)
                      exact full1 (g 10) (g 15) (g 17) (g 19)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full2 (g 10) (g 15) (g 17) (g 19)
                  · apply satOne (val5 g)
                    exact full3 (g 10) (g 15) (g 17) (g 19)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full4 (g 10) (g 15) (g 17) (g 19)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low0 (g 10) (g 15) (g 17) (g 19)
                    · apply satOne (val5 g)
                      exact low1 (g 10) (g 15) (g 17) (g 19)
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low2 (g 10) (g 15) (g 17) (g 19)
                  · apply satOne (val5 g)
                    exact low3 (g 10) (g 15) (g 17) (g 19)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low4 (g 10) (g 15) (g 17) (g 19)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low5 (g 10) (g 15) (g 17) (g 19)
                    · apply satOne (val5 g)
                      exact low6 (g 10) (g 15) (g 17) (g 19)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low7 (g 10) (g 15) (g 17) (g 19)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low8 (g 10) (g 15) (g 17) (g 19)
                    · apply satOne (val5 g)
                      exact low9 (g 10) (g 15) (g 17) (g 19)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low10 (g 10) (g 15) (g 17) (g 19)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low11 (g 10) (g 15) (g 17) (g 19)
                    · apply satOne (val5 g)
                      exact low12 (g 10) (g 15) (g 17) (g 19)
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low13 (g 10) (g 15) (g 17) (g 19)
                  · apply satOne (val5 g)
                    exact low14 (g 10) (g 15) (g 17) (g 19)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low15 (g 10) (g 15) (g 17) (g 19)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full0 (g 3) (g 20) (g 21) (g 22)
                    · apply satOne (val5 g)
                      exact full1 (g 3) (g 20) (g 21) (g 22)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full2 (g 3) (g 20) (g 21) (g 22)
                  · apply satOne (val5 g)
                    exact full3 (g 3) (g 20) (g 21) (g 22)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full4 (g 3) (g 20) (g 21) (g 22)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low0 (g 3) (g 20) (g 21) (g 22)
                    · apply satOne (val5 g)
                      exact low1 (g 3) (g 20) (g 21) (g 22)
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low2 (g 3) (g 20) (g 21) (g 22)
                  · apply satOne (val5 g)
                    exact low3 (g 3) (g 20) (g 21) (g 22)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low4 (g 3) (g 20) (g 21) (g 22)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low5 (g 3) (g 20) (g 21) (g 22)
                    · apply satOne (val5 g)
                      exact low6 (g 3) (g 20) (g 21) (g 22)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low7 (g 3) (g 20) (g 21) (g 22)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low8 (g 3) (g 20) (g 21) (g 22)
                    · apply satOne (val5 g)
                      exact low9 (g 3) (g 20) (g 21) (g 22)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low10 (g 3) (g 20) (g 21) (g 22)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low11 (g 3) (g 20) (g 21) (g 22)
                    · apply satOne (val5 g)
                      exact low12 (g 3) (g 20) (g 21) (g 22)
        · refine satAnd (val5 g) ?_ ?_
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low13 (g 3) (g 20) (g 21) (g 22)
                  · apply satOne (val5 g)
                    exact low14 (g 3) (g 20) (g 21) (g 22)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low15 (g 3) (g 20) (g 21) (g 22)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full0 (g 6) (g 20) (g 23) (g 24)
                    · apply satOne (val5 g)
                      exact full1 (g 6) (g 20) (g 23) (g 24)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full2 (g 6) (g 20) (g 23) (g 24)
                  · apply satOne (val5 g)
                    exact full3 (g 6) (g 20) (g 23) (g 24)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full4 (g 6) (g 20) (g 23) (g 24)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low0 (g 6) (g 20) (g 23) (g 24)
                    · apply satOne (val5 g)
                      exact low1 (g 6) (g 20) (g 23) (g 24)
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low2 (g 6) (g 20) (g 23) (g 24)
                  · apply satOne (val5 g)
                    exact low3 (g 6) (g 20) (g 23) (g 24)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low4 (g 6) (g 20) (g 23) (g 24)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low5 (g 6) (g 20) (g 23) (g 24)
                    · apply satOne (val5 g)
                      exact low6 (g 6) (g 20) (g 23) (g 24)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low7 (g 6) (g 20) (g 23) (g 24)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low8 (g 6) (g 20) (g 23) (g 24)
                    · apply satOne (val5 g)
                      exact low9 (g 6) (g 20) (g 23) (g 24)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low10 (g 6) (g 20) (g 23) (g 24)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low11 (g 6) (g 20) (g 23) (g 24)
                    · apply satOne (val5 g)
                      exact low12 (g 6) (g 20) (g 23) (g 24)
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low13 (g 6) (g 20) (g 23) (g 24)
                  · apply satOne (val5 g)
                    exact low14 (g 6) (g 20) (g 23) (g 24)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low15 (g 6) (g 20) (g 23) (g 24)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full0 (g 9) (g 21) (g 25) (g 26)
                    · apply satOne (val5 g)
                      exact full1 (g 9) (g 21) (g 25) (g 26)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full2 (g 9) (g 21) (g 25) (g 26)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full3 (g 9) (g 21) (g 25) (g 26)
                    · apply satOne (val5 g)
                      exact full4 (g 9) (g 21) (g 25) (g 26)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low0 (g 9) (g 21) (g 25) (g 26)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low1 (g 9) (g 21) (g 25) (g 26)
                    · apply satOne (val5 g)
                      exact low2 (g 9) (g 21) (g 25) (g 26)
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low3 (g 9) (g 21) (g 25) (g 26)
                  · apply satOne (val5 g)
                    exact low4 (g 9) (g 21) (g 25) (g 26)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low5 (g 9) (g 21) (g 25) (g 26)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low6 (g 9) (g 21) (g 25) (g 26)
                    · apply satOne (val5 g)
                      exact low7 (g 9) (g 21) (g 25) (g 26)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low8 (g 9) (g 21) (g 25) (g 26)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low9 (g 9) (g 21) (g 25) (g 26)
                    · apply satOne (val5 g)
                      exact low10 (g 9) (g 21) (g 25) (g 26)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low11 (g 9) (g 21) (g 25) (g 26)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low12 (g 9) (g 21) (g 25) (g 26)
                    · apply satOne (val5 g)
                      exact low13 (g 9) (g 21) (g 25) (g 26)
      · refine satAnd (val5 g) ?_ ?_
        · refine satAnd (val5 g) ?_ ?_
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low14 (g 9) (g 21) (g 25) (g 26)
                  · apply satOne (val5 g)
                    exact low15 (g 9) (g 21) (g 25) (g 26)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full0 (g 11) (g 23) (g 25) (g 27)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full1 (g 11) (g 23) (g 25) (g 27)
                    · apply satOne (val5 g)
                      exact full2 (g 11) (g 23) (g 25) (g 27)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full3 (g 11) (g 23) (g 25) (g 27)
                  · apply satOne (val5 g)
                    exact full4 (g 11) (g 23) (g 25) (g 27)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low0 (g 11) (g 23) (g 25) (g 27)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low1 (g 11) (g 23) (g 25) (g 27)
                    · apply satOne (val5 g)
                      exact low2 (g 11) (g 23) (g 25) (g 27)
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low3 (g 11) (g 23) (g 25) (g 27)
                  · apply satOne (val5 g)
                    exact low4 (g 11) (g 23) (g 25) (g 27)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low5 (g 11) (g 23) (g 25) (g 27)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low6 (g 11) (g 23) (g 25) (g 27)
                    · apply satOne (val5 g)
                      exact low7 (g 11) (g 23) (g 25) (g 27)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low8 (g 11) (g 23) (g 25) (g 27)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low9 (g 11) (g 23) (g 25) (g 27)
                    · apply satOne (val5 g)
                      exact low10 (g 11) (g 23) (g 25) (g 27)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low11 (g 11) (g 23) (g 25) (g 27)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low12 (g 11) (g 23) (g 25) (g 27)
                    · apply satOne (val5 g)
                      exact low13 (g 11) (g 23) (g 25) (g 27)
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low14 (g 11) (g 23) (g 25) (g 27)
                  · apply satOne (val5 g)
                    exact low15 (g 11) (g 23) (g 25) (g 27)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full0 (g 14) (g 22) (g 28) (g 29)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full1 (g 14) (g 22) (g 28) (g 29)
                    · apply satOne (val5 g)
                      exact full2 (g 14) (g 22) (g 28) (g 29)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full3 (g 14) (g 22) (g 28) (g 29)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full4 (g 14) (g 22) (g 28) (g 29)
                    · apply satOne (val5 g)
                      exact low0 (g 14) (g 22) (g 28) (g 29)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low1 (g 14) (g 22) (g 28) (g 29)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low2 (g 14) (g 22) (g 28) (g 29)
                    · apply satOne (val5 g)
                      exact low3 (g 14) (g 22) (g 28) (g 29)
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low4 (g 14) (g 22) (g 28) (g 29)
                  · apply satOne (val5 g)
                    exact low5 (g 14) (g 22) (g 28) (g 29)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low6 (g 14) (g 22) (g 28) (g 29)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low7 (g 14) (g 22) (g 28) (g 29)
                    · apply satOne (val5 g)
                      exact low8 (g 14) (g 22) (g 28) (g 29)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low9 (g 14) (g 22) (g 28) (g 29)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low10 (g 14) (g 22) (g 28) (g 29)
                    · apply satOne (val5 g)
                      exact low11 (g 14) (g 22) (g 28) (g 29)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low12 (g 14) (g 22) (g 28) (g 29)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low13 (g 14) (g 22) (g 28) (g 29)
                    · apply satOne (val5 g)
                      exact low14 (g 14) (g 22) (g 28) (g 29)
        · refine satAnd (val5 g) ?_ ?_
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low15 (g 14) (g 22) (g 28) (g 29)
                  · apply satOne (val5 g)
                    exact full0 (g 16) (g 24) (g 28) (g 30)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full1 (g 16) (g 24) (g 28) (g 30)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full2 (g 16) (g 24) (g 28) (g 30)
                    · apply satOne (val5 g)
                      exact full3 (g 16) (g 24) (g 28) (g 30)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full4 (g 16) (g 24) (g 28) (g 30)
                  · apply satOne (val5 g)
                    exact low0 (g 16) (g 24) (g 28) (g 30)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low1 (g 16) (g 24) (g 28) (g 30)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low2 (g 16) (g 24) (g 28) (g 30)
                    · apply satOne (val5 g)
                      exact low3 (g 16) (g 24) (g 28) (g 30)
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low4 (g 16) (g 24) (g 28) (g 30)
                  · apply satOne (val5 g)
                    exact low5 (g 16) (g 24) (g 28) (g 30)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low6 (g 16) (g 24) (g 28) (g 30)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low7 (g 16) (g 24) (g 28) (g 30)
                    · apply satOne (val5 g)
                      exact low8 (g 16) (g 24) (g 28) (g 30)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low9 (g 16) (g 24) (g 28) (g 30)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low10 (g 16) (g 24) (g 28) (g 30)
                    · apply satOne (val5 g)
                      exact low11 (g 16) (g 24) (g 28) (g 30)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low12 (g 16) (g 24) (g 28) (g 30)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low13 (g 16) (g 24) (g 28) (g 30)
                    · apply satOne (val5 g)
                      exact low14 (g 16) (g 24) (g 28) (g 30)
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low15 (g 16) (g 24) (g 28) (g 30)
                  · apply satOne (val5 g)
                    exact full0 (g 18) (g 26) (g 29) (g 31)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full1 (g 18) (g 26) (g 29) (g 31)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full2 (g 18) (g 26) (g 29) (g 31)
                    · apply satOne (val5 g)
                      exact full3 (g 18) (g 26) (g 29) (g 31)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full4 (g 18) (g 26) (g 29) (g 31)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low0 (g 18) (g 26) (g 29) (g 31)
                    · apply satOne (val5 g)
                      exact low1 (g 18) (g 26) (g 29) (g 31)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low2 (g 18) (g 26) (g 29) (g 31)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low3 (g 18) (g 26) (g 29) (g 31)
                    · apply satOne (val5 g)
                      exact low4 (g 18) (g 26) (g 29) (g 31)
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low5 (g 18) (g 26) (g 29) (g 31)
                  · apply satOne (val5 g)
                    exact low6 (g 18) (g 26) (g 29) (g 31)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low7 (g 18) (g 26) (g 29) (g 31)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low8 (g 18) (g 26) (g 29) (g 31)
                    · apply satOne (val5 g)
                      exact low9 (g 18) (g 26) (g 29) (g 31)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low10 (g 18) (g 26) (g 29) (g 31)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low11 (g 18) (g 26) (g 29) (g 31)
                    · apply satOne (val5 g)
                      exact low12 (g 18) (g 26) (g 29) (g 31)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low13 (g 18) (g 26) (g 29) (g 31)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low14 (g 18) (g 26) (g 29) (g 31)
                    · apply satOne (val5 g)
                      exact low15 (g 18) (g 26) (g 29) (g 31)
  · refine satAnd (val5 g) ?_ ?_
    · refine satAnd (val5 g) ?_ ?_
      · refine satAnd (val5 g) ?_ ?_
        · refine satAnd (val5 g) ?_ ?_
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full0 (g 19) (g 27) (g 30) (g 31)
                  · apply satOne (val5 g)
                    exact full1 (g 19) (g 27) (g 30) (g 31)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact full2 (g 19) (g 27) (g 30) (g 31)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact full3 (g 19) (g 27) (g 30) (g 31)
                    · apply satOne (val5 g)
                      exact full4 (g 19) (g 27) (g 30) (g 31)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low0 (g 19) (g 27) (g 30) (g 31)
                  · apply satOne (val5 g)
                    exact low1 (g 19) (g 27) (g 30) (g 31)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low2 (g 19) (g 27) (g 30) (g 31)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low3 (g 19) (g 27) (g 30) (g 31)
                    · apply satOne (val5 g)
                      exact low4 (g 19) (g 27) (g 30) (g 31)
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low5 (g 19) (g 27) (g 30) (g 31)
                  · apply satOne (val5 g)
                    exact low6 (g 19) (g 27) (g 30) (g 31)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low7 (g 19) (g 27) (g 30) (g 31)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low8 (g 19) (g 27) (g 30) (g 31)
                    · apply satOne (val5 g)
                      exact low9 (g 19) (g 27) (g 30) (g 31)
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low10 (g 19) (g 27) (g 30) (g 31)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low11 (g 19) (g 27) (g 30) (g 31)
                    · apply satOne (val5 g)
                      exact low12 (g 19) (g 27) (g 30) (g 31)
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact low13 (g 19) (g 27) (g 30) (g 31)
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact low14 (g 19) (g 27) (g 30) (g 31)
                    · apply satOne (val5 g)
                      exact low15 (g 19) (g 27) (g 30) (g 31)
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 1 []) (centerB g 0) (threshold 0 [])
                  · apply satOne (val5 g)
                    exact gate1 (threshold 1 []) (centerB g 0) (threshold 0 [])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 1 []) (centerB g 0) (threshold 0 [])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 1 []) (centerB g 0) (threshold 0 [])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 2 []) (centerB g 0) (threshold 1 [])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 2 []) (centerB g 0) (threshold 1 [])
                  · apply satOne (val5 g)
                    exact gate2 (threshold 2 []) (centerB g 0) (threshold 1 [])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 2 []) (centerB g 0) (threshold 1 [])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 3 []) (centerB g 0) (threshold 2 [])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 3 []) (centerB g 0) (threshold 2 [])
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 3 []) (centerB g 0) (threshold 2 [])
                  · apply satOne (val5 g)
                    exact gate3 (threshold 3 []) (centerB g 0) (threshold 2 [])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 4 []) (centerB g 0) (threshold 3 [])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 4 []) (centerB g 0) (threshold 3 [])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 4 []) (centerB g 0) (threshold 3 [])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 4 []) (centerB g 0) (threshold 3 [])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 5 []) (centerB g 0) (threshold 4 [])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 5 []) (centerB g 0) (threshold 4 [])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 5 []) (centerB g 0) (threshold 4 [])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 5 []) (centerB g 0) (threshold 4 [])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 1 [centerB g 0]) (centerB g 1) (threshold 0 [centerB g 0])
        · refine satAnd (val5 g) ?_ ?_
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 1 [centerB g 0]) (centerB g 1) (threshold 0 [centerB g 0])
                  · apply satOne (val5 g)
                    exact gate2 (threshold 1 [centerB g 0]) (centerB g 1) (threshold 0 [centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 1 [centerB g 0]) (centerB g 1) (threshold 0 [centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 2 [centerB g 0]) (centerB g 1) (threshold 1 [centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 2 [centerB g 0]) (centerB g 1) (threshold 1 [centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 2 [centerB g 0]) (centerB g 1) (threshold 1 [centerB g 0])
                  · apply satOne (val5 g)
                    exact gate3 (threshold 2 [centerB g 0]) (centerB g 1) (threshold 1 [centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 3 [centerB g 0]) (centerB g 1) (threshold 2 [centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 3 [centerB g 0]) (centerB g 1) (threshold 2 [centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 3 [centerB g 0]) (centerB g 1) (threshold 2 [centerB g 0])
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 3 [centerB g 0]) (centerB g 1) (threshold 2 [centerB g 0])
                  · apply satOne (val5 g)
                    exact gate0 (threshold 4 [centerB g 0]) (centerB g 1) (threshold 3 [centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 4 [centerB g 0]) (centerB g 1) (threshold 3 [centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 4 [centerB g 0]) (centerB g 1) (threshold 3 [centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 4 [centerB g 0]) (centerB g 1) (threshold 3 [centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 5 [centerB g 0]) (centerB g 1) (threshold 4 [centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 5 [centerB g 0]) (centerB g 1) (threshold 4 [centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 5 [centerB g 0]) (centerB g 1) (threshold 4 [centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 5 [centerB g 0]) (centerB g 1) (threshold 4 [centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 1 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 0 [centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 1 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 0 [centerB g 1, centerB g 0])
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 1 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 0 [centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate3 (threshold 1 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 0 [centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 2 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 1 [centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 2 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 1 [centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 2 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 1 [centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 2 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 1 [centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 3 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 2 [centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 3 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 2 [centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 3 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 2 [centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 3 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 2 [centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 4 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 3 [centerB g 1, centerB g 0])
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 4 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 3 [centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate2 (threshold 4 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 3 [centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 4 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 3 [centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 5 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 4 [centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 5 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 4 [centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 5 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 4 [centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 5 [centerB g 1, centerB g 0]) (centerB g 2) (threshold 4 [centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 1 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 0 [centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 1 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 0 [centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 1 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 0 [centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 1 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 0 [centerB g 2, centerB g 1, centerB g 0])
      · refine satAnd (val5 g) ?_ ?_
        · refine satAnd (val5 g) ?_ ?_
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 2 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 1 [centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate1 (threshold 2 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 1 [centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 2 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 1 [centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 2 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 1 [centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 3 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 2 [centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 3 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 2 [centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate2 (threshold 3 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 2 [centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 3 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 2 [centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 4 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 3 [centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 4 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 3 [centerB g 2, centerB g 1, centerB g 0])
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 4 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 3 [centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate3 (threshold 4 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 3 [centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 5 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 4 [centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 5 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 4 [centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 5 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 4 [centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 5 [centerB g 2, centerB g 1, centerB g 0]) (centerB g 3) (threshold 4 [centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 1 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 0 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 1 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 0 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 1 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 0 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 1 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 0 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 2 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 1 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 2 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 1 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate2 (threshold 2 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 1 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 2 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 1 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 3 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 2 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 3 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 2 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 3 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 2 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 3 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 2 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 4 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 3 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 4 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 3 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 4 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 3 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 4 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 3 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 5 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 4 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate1 (threshold 5 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 4 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 5 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 4 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 5 [centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 4) (threshold 4 [centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 1 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 0 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 1 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 0 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 1 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 0 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 1 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 0 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 2 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 1 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 2 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 1 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 2 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 1 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
        · refine satAnd (val5 g) ?_ ?_
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 2 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 1 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate0 (threshold 3 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 2 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 3 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 2 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 3 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 2 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 3 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 2 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 4 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 3 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate1 (threshold 4 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 3 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 4 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 3 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 4 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 3 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 5 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 4 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 5 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 4 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate2 (threshold 5 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 4 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 5 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 5) (threshold 4 [centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 1 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 0 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 1 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 0 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 1 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 0 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 1 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 0 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 2 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 1 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 2 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 1 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 2 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 1 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 2 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 1 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 3 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 2 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate1 (threshold 3 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 2 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 3 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 2 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 3 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 2 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 4 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 3 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 4 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 3 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 4 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 3 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 4 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 3 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 5 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 4 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 5 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 4 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 5 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 4 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 5 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 6) (threshold 4 [centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate0 (threshold 1 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 0 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 1 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 0 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 1 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 0 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 1 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 0 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 2 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 1 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 2 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 1 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 2 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 1 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 2 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 1 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 3 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 2 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 3 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 2 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
    · refine satAnd (val5 g) ?_ ?_
      · refine satAnd (val5 g) ?_ ?_
        · refine satAnd (val5 g) ?_ ?_
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 3 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 2 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate3 (threshold 3 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 2 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 4 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 3 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 4 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 3 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 4 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 3 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 4 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 3 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate0 (threshold 5 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 4 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 5 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 4 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 5 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 4 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 5 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 7) (threshold 4 [centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 1 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 0 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate1 (threshold 1 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 0 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 1 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 0 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 1 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 0 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 2 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 1 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 2 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 1 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 2 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 1 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 2 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 1 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 3 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 2 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 3 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 2 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 3 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 2 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 3 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 2 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate0 (threshold 4 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 3 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 4 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 3 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 4 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 3 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 4 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 3 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 5 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 4 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate1 (threshold 5 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 4 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 5 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 4 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 5 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 8) (threshold 4 [centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 1 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 0 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 1 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 0 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate2 (threshold 1 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 0 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 1 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 0 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 2 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 1 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 2 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 1 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 2 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 1 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 2 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 1 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 3 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 2 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 3 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 2 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 3 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 2 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 3 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 2 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
        · refine satAnd (val5 g) ?_ ?_
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 4 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 3 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate1 (threshold 4 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 3 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 4 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 3 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 4 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 3 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 5 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 4 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 5 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 4 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate2 (threshold 5 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 4 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 5 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 9) (threshold 4 [centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 1 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 0 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 1 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 0 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 1 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 0 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate3 (threshold 1 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 0 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 2 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 1 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 2 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 1 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 2 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 1 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 2 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 1 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 3 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 2 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 3 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 2 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 3 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 2 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 3 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 2 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 4 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 3 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 4 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 3 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate2 (threshold 4 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 3 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 4 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 3 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 5 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 4 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 5 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 4 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 5 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 4 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 5 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 10) (threshold 4 [centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 1 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 0 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 1 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 0 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 1 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 0 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 1 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 0 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 2 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 1 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate1 (threshold 2 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 1 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 2 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 1 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 2 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 1 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 3 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 2 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 3 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 2 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 3 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 2 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 3 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 2 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 4 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 3 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 4 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 3 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 4 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 3 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
      · refine satAnd (val5 g) ?_ ?_
        · refine satAnd (val5 g) ?_ ?_
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 4 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 3 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate0 (threshold 5 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 4 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 5 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 4 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 5 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 4 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 5 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 11) (threshold 4 [centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 1 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 0 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate1 (threshold 1 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 0 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 1 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 0 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 1 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 0 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 2 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 1 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 2 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 1 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate2 (threshold 2 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 1 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 2 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 1 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 3 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 2 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 3 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 2 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 3 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 2 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 3 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 2 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 4 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 3 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 4 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 3 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 4 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 3 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 4 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 3 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 5 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 4 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate1 (threshold 5 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 4 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 5 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 4 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 5 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 12) (threshold 4 [centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 1 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 0 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 1 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 0 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 1 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 0 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 1 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 0 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 2 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 1 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 2 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 1 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 2 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 1 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 2 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 1 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate0 (threshold 3 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 2 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 3 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 2 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 3 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 2 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 3 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 2 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 4 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 3 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 4 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 3 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 4 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 3 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 4 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 3 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 5 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 4 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 5 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 4 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
        · refine satAnd (val5 g) ?_ ?_
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 5 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 4 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate3 (threshold 5 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 13) (threshold 4 [centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 1 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 0 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 1 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 0 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 1 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 0 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 1 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 0 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate0 (threshold 2 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 1 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 2 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 1 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 2 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 1 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 2 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 1 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 3 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 2 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate1 (threshold 3 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 2 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 3 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 2 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 3 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 2 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate0 (threshold 4 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 3 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 4 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 3 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 4 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 3 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 4 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 3 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 5 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 4 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 5 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 4 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 5 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 4 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
          · refine satAnd (val5 g) ?_ ?_
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 5 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 14) (threshold 4 [centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate0 (threshold 1 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 0 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate1 (threshold 1 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 0 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate2 (threshold 1 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 0 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate3 (threshold 1 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 0 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 2 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 1 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 2 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 1 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 2 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 1 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 2 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 1 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 3 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 2 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 3 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 2 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
            · refine satAnd (val5 g) ?_ ?_
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 3 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 2 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · apply satOne (val5 g)
                    exact gate3 (threshold 3 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 2 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate0 (threshold 4 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 3 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate1 (threshold 4 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 3 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate2 (threshold 4 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 3 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
              · refine satAnd (val5 g) ?_ ?_
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate3 (threshold 4 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 3 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate0 (threshold 5 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 4 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact gate1 (threshold 5 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 4 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                · refine satAnd (val5 g) ?_ ?_
                  · apply satOne (val5 g)
                    exact gate2 (threshold 5 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 4 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                  · refine satAnd (val5 g) ?_ ?_
                    · apply satOne (val5 g)
                      exact gate3 (threshold 5 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0]) (centerB g 15) (threshold 4 [centerB g 14, centerB g 13, centerB g 12, centerB g 11, centerB g 10, centerB g 9, centerB g 8, centerB g 7, centerB g 6, centerB g 5, centerB g 4, centerB g 3, centerB g 2, centerB g 1, centerB g 0])
                    · apply satOne (val5 g)
                      exact fun h => h hC

#print axioms imposs5
end Erdos86FourCube.Q4Proof
