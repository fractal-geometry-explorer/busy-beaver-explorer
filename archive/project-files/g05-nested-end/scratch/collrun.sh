for s in $(seq 1 $1); do
python3 -c "
import random; random.seed($s)
j=random.randint(0,4); m=random.randint(1,12)
ds=[random.choice([1,1,3])]+[random.choice([1,1,1,3,5,7,9]) for _ in range(m-1)]
print(6*j+6, ','.join(map(str,ds)))" | (read r d; ./coll $r $d $2)
done | sed 's/_1\(_1\)*$/&/' | sort | uniq -c | sort -rn
