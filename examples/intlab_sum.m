function C = intlab_sum(path)
% In an initialized INTLAB session, run from the repository root:
% addpath('interop/intlab', 'examples'); intlab_sum('square-sum.toml');
A = [infsup(1, 2), infsup(2, 3);
     infsup(3, 4), infsup(4, 5)];
B = [infsup(-1, 1), infsup(0, 1);
     infsup(1, 2),  infsup(2, 4)];
C = A + B;

[fid, message] = fopen(path, 'wt');
if fid == -1, error('%s', message); end
cleanup = onCleanup(@() fclose(fid));
fprintf(fid, 'operation = "add"\nname = "SquareSum"\n');
labels = {'A', 'B', 'result'};
matrices = {A, B, C};
for k = 1:numel(labels)
    fprintf(fid, '[%s]\n', labels{k});
    intval2lean_write_value(fid, matrices{k});
end
end
