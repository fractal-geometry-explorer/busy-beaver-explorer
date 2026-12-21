for s in $(seq $1 $2); do
python3 -c "
import random; random.seed($s)
j=random.randint(0,4); m=random.randint(1,14)
ds=[random.choice([1,1,1,3,5])]+[random.choice([1,1,1,1,3,5,7,9,11]) for _ in range(m-1)]
print(6*j+6, ','.join(map(str,ds)))" | (read r d; ./shapes $r $d $3)
done
